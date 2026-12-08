"""Train the core to write the next step, given the state Lean left behind.

This is the job the rung model could not do. It learned to emit one word from a
ten-word vocabulary, and the measurement said the vocabulary was the problem:
bare ``simp`` closes nine goals in ten, so there was almost nothing to choose
between and the model's 92% was ``simp``'s coverage rather than its judgement.

A step is a different object. It names a hypothesis, a lemma, a constructor, or
an induction case, and it is written against a state: the hypotheses and the
target that the compiler produced. ``corpus/proofsteps.py`` builds those pairs
by replaying Mathlib's own proofs, and this loop learns from them.

The loss is masked to the step. Scoring the state bytes would teach the model to
predict goals it is told, which is most of the corpus and none of the task: what
has to be predicted is the tactic, so only the bytes after the ``STEP`` marker
contribute. The prompt at inference is the same shape as the document here, so
nothing has to be reformatted between training and the search.

Run: python training/train_steps.py [--steps 600] [--corpus /data/ornith-byte/proofsteps]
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
MARKER = b"STEP "
NL = 10


def step_mask(ids):
    """Positions inside a step, so the state is context rather than a target.

    A document is ``STATE <state>\\nSTEP <step>\\n`` and a step is written on one
    line, so a step region runs from after the marker to the next newline. The
    marker itself is excluded: at inference it is given.
    """
    # A window carries structure tokens (BOS, EOT) alongside bytes, so the ids
    # have to be flattened to bytes before they can be compared with a marker.
    # A structure token is mapped to 0, which no marker contains.
    arr = np.asarray(ids, dtype=np.int64).reshape(-1)
    raw = bytes(np.where(arr < 256, arr, 0).tolist())
    mask = np.zeros(len(raw), dtype=bool)
    at = raw.find(MARKER)
    while at >= 0:
        start = at + len(MARKER)
        end = raw.find(b"\n", start)
        if end < 0:
            end = len(raw)
        mask[start:end] = True
        at = raw.find(MARKER, end)
    return mask


def masked_ce(lg, ids, amp=True):
    """Cross-entropy over the step bytes only."""
    tgt = ids[:, 1:]
    ce = F.cross_entropy(lg[:, :-1].reshape(-1, VOCAB), tgt.reshape(-1),
                         reduction="none")
    w = torch.from_numpy(
        np.stack([step_mask(r.tolist())[1:] for r in ids.cpu().numpy()])
    ).to(ids.device).reshape(-1).float()
    return (ce * w).sum() / w.sum().clamp(min=1)


def lr_at(pos, total, args):
    if pos < args.warmup:
        return args.lr * (pos + 1) / max(1, args.warmup)
    span = max(1, total - args.warmup)
    t = min(1.0, (pos - args.warmup) / span)
    return args.lr * (args.min_lr
                      + (1 - args.min_lr) * 0.5 * (1 + math.cos(math.pi * t)))


def autocast_for(dev, amp):
    if dev.type != "cuda":
        return torch.autocast("cpu", enabled=False)
    return (torch.autocast("cuda", dtype=torch.bfloat16) if amp
            else torch.autocast("cuda", enabled=False))


def batch_at(ds, idxs, dev):
    return torch.from_numpy(
        np.stack([np.asarray(ds[int(j)][0]) for j in idxs])).long().to(dev)


@torch.no_grad()
def val_ce(model, va, args, n=48):
    model.eval()
    dev = next(model.parameters()).device
    tot, npos = 0.0, 0
    for i in range(0, min(n, len(va)), 8):
        idxs = list(range(i, min(i + 8, len(va))))
        ids = batch_at(va, idxs, dev)
        with autocast_for(dev, bool(args.amp)):
            out = model(ids, ids_cpu=ids.cpu(), persistent_index=None)
            lg = (out[0] if isinstance(out, tuple) else out).float()
        ce = F.cross_entropy(lg[:, :-1].reshape(-1, VOCAB),
                             ids[:, 1:].reshape(-1), reduction="none")
        w = torch.from_numpy(
            np.stack([step_mask(r.tolist())[1:] for r in ids.cpu().numpy()])
        ).to(dev).reshape(-1).float()
        tot += float((ce * w).sum())
        npos += int(w.sum())
    model.train()
    return tot / max(1, npos)


def save(path, model, ck, step, valce):
    payload = {"model": model.state_dict(), "arm": ck.get("arm", "v6_full"),
               "gates": ck.get("gates", {}), "steps": step,
               "val_ce_step": valce, "task": "step"}
    if ck.get("arm_kw") is not None:
        payload["arm_kw"] = ck["arm_kw"]
    tmp = path + ".tmp"
    torch.save(payload, tmp)
    os.replace(tmp, path)


def run():
    ap = argparse.ArgumentParser()
    ap.add_argument("--corpus", default="/data/ornith-byte/proofsteps")
    ap.add_argument("--init", default=None)
    ap.add_argument("--steps", type=int, default=600)
    ap.add_argument("--batch", type=int, default=32)
    ap.add_argument("--seq", type=int, default=512)
    ap.add_argument("--lr", type=float, default=3e-4)
    ap.add_argument("--warmup", type=int, default=50)
    ap.add_argument("--min-lr", type=float, default=0.1)
    ap.add_argument("--clip", type=float, default=1.0)
    ap.add_argument("--amp", type=int, default=1)
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--eval-every", type=int, default=100)
    ap.add_argument("--out", default="/data/ornith-byte/runs/proofsteps.pt")
    ap.add_argument("--log", default="/data/ornith-byte/runs/proofsteps.jsonl")
    ap.add_argument("--dev", default=None)
    a = ap.parse_args()
    if a.init is None:
        a.init = ckpt()
    tr = PlainDataset(os.path.join(a.corpus, "train"), seq_len=a.seq)
    va = PlainDataset(os.path.join(a.corpus, "val"), seq_len=a.seq)
    model, ck = load_model(a.init, dev=a.dev)
    dev = next(model.parameters()).device
    for p in model.parameters():
        p.requires_grad_(True)
    opt = torch.optim.AdamW(model.parameters(), lr=a.lr, weight_decay=0.01)
    model.train()
    base = val_ce(model, va, a)
    print("STEPS-TRAIN windows %d  val %d  dev %s  base val_ce_step %.4f"
          % (len(tr), len(va), dev, base), flush=True)
    os.makedirs(os.path.dirname(a.log), exist_ok=True)
    rng = np.random.default_rng(a.seed)
    order = rng.permutation(len(tr))
    cursor, ema, t0 = 0, None, time.time()
    with open(a.log, "a", buffering=1) as log:
        for step in range(a.steps):
            if cursor + a.batch > len(order):
                order = rng.permutation(len(tr))
                cursor = 0
            idxs = order[cursor:cursor + a.batch]
            cursor += a.batch
            ids = batch_at(tr, idxs, dev)
            lr = lr_at(step, a.steps, a)
            for g in opt.param_groups:
                g["lr"] = lr
            with autocast_for(dev, bool(a.amp)):
                out = model(ids, ids_cpu=ids.cpu(), persistent_index=None)
                lg = (out[0] if isinstance(out, tuple) else out).float()
            loss = masked_ce(lg, ids)
            opt.zero_grad(set_to_none=True)
            loss.backward()
            torch.nn.utils.clip_grad_norm_(model.parameters(), a.clip)
            opt.step()
            l = float(loss.detach())
            ema = l if ema is None else 0.95 * ema + 0.05 * l
            if (step + 1) % 25 == 0:
                log.write(json.dumps({
                    "stage": "train", "step": step + 1, "loss": round(l, 4),
                    "ema": round(ema, 4), "lr": float("%.2e" % lr),
                    "elapsed_s": round(time.time() - t0, 1)}) + "\n")
            if (step + 1) % a.eval_every == 0 or (step + 1) == a.steps:
                v = val_ce(model, va, a)
                log.write(json.dumps({
                    "stage": "val", "step": step + 1,
                    "val_ce_step": round(v, 4),
                    "elapsed_s": round(time.time() - t0, 1)}) + "\n")
                save(a.out, model, ck, step + 1, v)
        final = val_ce(model, va, a)
        log.write(json.dumps({"stage": "final", "step": a.steps,
                              "val_ce_step": round(final, 4),
                              "base_val_ce_step": round(base, 4),
                              "elapsed_s": round(time.time() - t0, 1)}) + "\n")
    save(a.out, model, ck, a.steps, final)
    print("STEPS-TRAIN-DONE base %.4f -> %.4f  %s"
          % (base, final, a.out), flush=True)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(run())
    except Exception:
        import traceback
        traceback.print_exc()
        sys.stdout.flush()
        raise
