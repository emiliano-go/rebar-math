"""Train the core on Lean, so "can it write a proof" is asked of a model that
has read proofs.

The branch's negative result (24 statements, 81 attempts, 0 compile) was
measured on a model that had never seen Lean. The codegen branch showed what
that gap is worth when closed: 5.4005 nats/byte down to 0.6873, and a model
that continues files it has never seen. This loop closes the same gap on the
Lean corpus, with the same core, the same window reader and the same four
things a run of this length needs -- a real corpus, an epoch-shuffled sampler,
warmup-and-cosine, and checkpoints that carry the architecture so
``core.load_model`` rebuilds them rather than substituting its default.

The step is launch-bound, so the batch is as large as memory allows and bf16
is what fits it; ``--dev cpu`` exists for the same reason it exists in the
codegen branch, to finish a measurement when the card is busy.

Run: python training/train.py [--steps 3000] [--init ...]
"""

import argparse
import json
import math
import os
import sys
import time

import numpy as np
import torch
import torch.nn.functional as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))
from core import PlainDataset, load_model  # noqa: E402
from rebar_paths import ckpt  # noqa: E402

VOCAB = 260


def lr_at(pos, total, args):
    """Linear warmup, then cosine to a floor, across ``pos`` of ``total`` steps."""
    if pos < args.warmup:
        return args.lr * (pos + 1) / max(1, args.warmup)
    span = max(1, total - args.warmup)
    t = min(1.0, (pos - args.warmup) / span)
    return args.lr * (args.min_lr
                      + (1 - args.min_lr) * 0.5 * (1 + math.cos(math.pi * t)))


def autocast_for(dev, amp):
    if dev.type != "cuda":
        return torch.autocast("cpu", enabled=False)
    return torch.autocast("cuda", dtype=torch.bfloat16) if amp \
        else torch.autocast("cuda", enabled=False)


def loss_of(model, ids, amp):
    """Next-byte cross-entropy over a batch of windows."""
    with autocast_for(ids.device, amp):
        out = model(ids, ids_cpu=ids.cpu(), persistent_index=None)
        lg = (out[0] if isinstance(out, tuple) else out).float()
        return F.cross_entropy(lg[:, :-1].reshape(-1, VOCAB),
                               ids[:, 1:].reshape(-1)), lg


@torch.no_grad()
def val_ce(model, va, args, n=64):
    """Held-out CE over bytes only: markers are structure, not text."""
    tot, npos = 0.0, 0
    model.eval()
    dev = next(model.parameters()).device
    nv = min(n, len(va))
    for i in range(0, nv, 8):
        idxs = list(range(i, min(i + 8, nv)))
        ids = torch.from_numpy(
            np.stack([np.asarray(va[j][0]) for j in idxs])).long().to(dev)
        with autocast_for(ids.device, bool(args.amp)):
            out = model(ids, ids_cpu=ids.cpu(), persistent_index=None)
            lg = (out[0] if isinstance(out, tuple) else out).float()
            tgt = ids[:, 1:].reshape(-1)
            is_byte = tgt < 256
            ce = F.cross_entropy(lg[:, :-1].reshape(-1, VOCAB), tgt,
                                 reduction="none")
            tot += float(ce[is_byte].sum())
            npos += int(is_byte.sum())
    model.train()
    return tot / npos


def save(path, model, ck, step, tokens, valce, opt=None):
    payload = {"model": model.state_dict(), "arm": ck.get("arm", "v6_full"),
               "gates": ck.get("gates", {}),
               "steps": step, "tokens_seen": tokens, "val_ce": valce}
    # core.load_model reads arm_kw with .get(..., default), so a present-but-None
    # key defeats the default and the checkpoint cannot be rebuilt. Record it
    # only when the source checkpoint carries one.
    if ck.get("arm_kw") is not None:
        payload["arm_kw"] = ck["arm_kw"]
    if opt is not None:
        payload["opt"] = opt.state_dict()
    tmp = path + ".tmp"
    torch.save(payload, tmp)
    os.replace(tmp, path)


def run():
    ap = argparse.ArgumentParser()
    ap.add_argument("--train", default="/data/ornith-byte/lean/train")
    ap.add_argument("--val", default="/data/ornith-byte/lean/val")
    ap.add_argument("--init", default=None, help="checkpoint to start from")
    ap.add_argument("--resume", default=None, help="checkpoint with optimizer state")
    ap.add_argument("--steps", type=int, default=3000)
    ap.add_argument("--batch", type=int, default=32)
    ap.add_argument("--seq", type=int, default=512)
    ap.add_argument("--lr", type=float, default=3e-4)
    ap.add_argument("--warmup", type=int, default=100)
    ap.add_argument("--min-lr", type=float, default=0.1,
                    help="floor as a fraction of --lr")
    ap.add_argument("--clip", type=float, default=1.0)
    ap.add_argument("--amp", type=int, default=1)
    ap.add_argument("--restart", type=int, default=1,
                    help="anneal across this leg only")
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--eval-every", type=int, default=250)
    ap.add_argument("--save-every", type=int, default=500)
    ap.add_argument("--out", default="/data/ornith-byte/runs/lean.pt")
    ap.add_argument("--log", default="/data/ornith-byte/runs/lean.jsonl")
    ap.add_argument("--dev", default=None)
    a = ap.parse_args()
    if a.init is None and a.resume is None:
        a.init = ckpt()
    os.makedirs(os.path.dirname(a.log), exist_ok=True)

    tr = PlainDataset(a.train, seq_len=a.seq)
    va = PlainDataset(a.val, seq_len=a.seq)
    model, ck = load_model(a.resume or a.init, dev=a.dev)
    dev = next(model.parameters()).device
    # load_model is built for inference and freezes the weights; a trainer has
    # to ask for gradients back before the optimizer sees them.
    for p in model.parameters():
        p.requires_grad_(True)
    step0, tok0 = 0, 0
    opt = torch.optim.AdamW(model.parameters(), lr=a.lr, weight_decay=0.01)
    if a.resume and os.path.exists(a.resume):
        st = torch.load(a.resume, map_location="cpu", weights_only=False)
        step0 = int(st.get("steps", 0))
        tok0 = int(st.get("tokens_seen", 0))
        if st.get("opt"):
            opt.load_state_dict(st["opt"])
            for g in opt.param_groups:
                g["lr"] = a.lr
    base = step0 if a.restart else 0
    model.train()
    print("TRAIN %d windows  val %d  dev %s  step0 %d  steps %d"
          % (len(tr), len(va), dev, step0, a.steps), flush=True)
    print("BASE-VAL %.4f" % val_ce(model, va, a), flush=True)

    rng = np.random.default_rng(a.seed)
    order = rng.permutation(len(tr))
    cursor, ema, t0 = 0, None, time.time()
    with open(a.log, "a", buffering=1) as log:
        for step in range(step0, a.steps):
            if cursor + a.batch > len(order):
                order = rng.permutation(len(tr))
                cursor = 0
            idxs = order[cursor:cursor + a.batch]
            cursor += a.batch
            ids = torch.from_numpy(
                np.stack([tr[int(j)][0] for j in idxs])).long().to(dev)
            lr = lr_at(step - base, a.steps - base, a)
            for g in opt.param_groups:
                g["lr"] = lr
            loss, _ = loss_of(model, ids, bool(a.amp))
            opt.zero_grad(set_to_none=True)
            loss.backward()
            torch.nn.utils.clip_grad_norm_(model.parameters(), a.clip)
            opt.step()
            tokens = tok0 + (step + 1 - step0) * a.batch * a.seq
            l = float(loss.detach())
            ema = l if ema is None else 0.95 * ema + 0.05 * l
            if (step + 1) % 25 == 0:
                log.write(json.dumps({
                    "stage": "train", "step": step + 1,
                    "loss": round(l, 4), "ema": round(ema, 4),
                    "lr": float("%.2e" % lr), "mb": round(tokens / 1e6, 1),
                    "elapsed_s": round(time.time() - t0, 1)}) + "\n")
            if (step + 1) % a.eval_every == 0 or (step + 1) == a.steps:
                v = val_ce(model, va, a)
                log.write(json.dumps({
                    "stage": "val", "step": step + 1,
                    "val_ce_byte": round(v, 4),
                    "mb": round(tokens / 1e6, 1)}) + "\n")
                save(a.out, model, ck, step + 1, tokens, v, opt)
            elif (step + 1) % a.save_every == 0:
                save(a.out, model, ck, step + 1, tokens, None, opt)
        final = val_ce(model, va, a)
        log.write(json.dumps({
            "stage": "final", "step": a.steps,
            "val_ce_byte": round(final, 4),
            "elapsed_s": round(time.time() - t0, 1),
            "mb": round(tokens / 1e6, 1)}) + "\n")
    save(a.out, model, ck, a.steps, tokens, final, opt)
    print("TRAIN-DONE val_ce %.4f  mb %.1f  %s"
          % (final, tokens / 1e6, a.out), flush=True)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(run())
    except Exception:
        import traceback
        traceback.print_exc()
        sys.stdout.flush()
        raise
