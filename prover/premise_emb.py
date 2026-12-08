"""Premise retrieval by embedding, not by token overlap.

``premise.py`` scores a goal against a declaration's signature with
idf-weighted token overlap, and measured recall@5 2/8, @10 3/8 on the eval
set below. Its misses were structural: for "the derivative of sine" the
composition rule ``HasDerivAt.sin`` shares the goal's whole vocabulary and
outranks the lemma that applies. Vocabulary is not meaning.

This module keeps the index and the interface and replaces the scorer: every
signature is embedded with a small sentence encoder (default
all-MiniLM-L6-v2, 22.7 M parameters, cached locally), mean-pooled and L2
normalised, and a query is ranked by cosine. The name is still not a
feature - the text embedded is the statement only - so the recall@k number
stays comparable with the lexical one.

Measured on this machine: 176,459 declarations at ~430 short texts/s on CPU,
about 7 minutes for the whole index, 384 floats each (135 MB as float16).

Usage:
    python premise_emb.py --build
    python premise_emb.py --eval
    python premise_emb.py --query "HasDerivAt (fun x : Real => x^2) 6 3"
"""

import argparse
import json
import os
import re
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import premise as lex

VEC = os.environ.get("REBAR_PREMISE_EMB", "/tmp/rebar_premise_emb.npy")
NAMES = os.environ.get("REBAR_PREMISE_EMB_NAMES", "/tmp/rebar_premise_emb_names.json")
MODEL = os.environ.get("REBAR_EMB_MODEL", "sentence-transformers/all-MiniLM-L6-v2")
STATIC_MODEL = os.environ.get("REBAR_STATIC_MODEL",
                              "minishlab/potion-retrieval-32M")
BACKEND = os.environ.get("REBAR_EMB_BACKEND", "transformer")
# What gets embedded: the whole signature, or just its conclusion (the text
# after the first top-level colon). A static encoder averages token vectors,
# so the binder list dilutes the head constant; but the conclusion alone
# drops the hypotheses that say what the goal *is about*. Measured, not
# assumed - see the README table.
FOCUS = os.environ.get("REBAR_EMB_FOCUS", "full")
PROGRESS = os.environ.get("REBAR_PREMISE_EMB_PROGRESS",
                          "/tmp/rebar_premise_emb.progress.json")
MAXLEN = 64
# Measured on this machine under load: 88 texts/s at 8 threads, 65 at 4 and
# 16, so more threads oversubscribe. Batch size makes no difference.
THREADS = int(os.environ.get("REBAR_EMB_THREADS", "8"))
MAX_DECLS = int(os.environ.get("REBAR_EMB_MAX", "0"))

_CACHE = {}


def _encoder(model_name=MODEL):
    if model_name not in _CACHE:
        import torch
        from transformers import AutoModel, AutoTokenizer
        torch.set_num_threads(THREADS)
        tok = AutoTokenizer.from_pretrained(model_name)
        mdl = AutoModel.from_pretrained(model_name).eval()
        _CACHE[model_name] = (tok, mdl, torch)
    return _CACHE[model_name]


def conclusion(s):
    """The text after the first top-level colon: the statement's conclusion.

    Bracket depth is tracked so ``(x : ℝ)`` and ``[LinearOrder k]`` do not
    count; ``:=`` ends the search (a body is not a statement).
    """
    depth = 0
    for i, ch in enumerate(s):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == ":" and depth <= 0:
            if s[i + 1:i + 2] == "=":
                return s.strip()
            return s[i + 1:].strip()
    return s.strip()


def _text(s):
    return conclusion(s) if FOCUS == "conclusion" else s.strip()


HEAD = re.compile(r"^\s*(?:theorem|lemma)\s+[^\s:]+")


def goal_text(statement):
    """The claim, without the declaration header.

    "theorem lem_sin (x : ℝ) : HasDerivAt ..." and "(x : ℝ) : HasDerivAt ..."
    are the same goal, but a static encoder averages tokens, and the two
    bookkeeping words were enough to push the right lemma out of the top
    six (measured). The lexical scorer already drops them - they are stop
    words there - so removing them here keeps the two retrievers comparable.
    """
    return HEAD.sub("", statement).strip()


def _static(model_name=STATIC_MODEL):
    if model_name not in _CACHE:
        from model2vec import StaticModel
        _CACHE[model_name] = StaticModel.from_pretrained(model_name)
    return _CACHE[model_name]


def embed_texts(texts, batch=256, model_name=MODEL, maxlen=MAXLEN):
    if BACKEND == "static":
        # A static retriever is a token-lookup model: measured 1173 short
        # texts/s here against 88 for the transformer, so the whole index
        # costs 2.5 minutes instead of 33.
        v = np.asarray(_static().encode(list(texts), show_progress_bar=False),
                       dtype=np.float32)
        norm = np.linalg.norm(v, axis=1, keepdims=True)
        return (v / np.maximum(norm, 1e-12)).astype(np.float16)
    tok, mdl, torch = _encoder(model_name)
    dim = mdl.config.hidden_size
    out = np.zeros((len(texts), dim), dtype=np.float16)
    with torch.no_grad():
        for i in range(0, len(texts), batch):
            chunk = texts[i:i + batch]
            b = tok(chunk, padding=True, truncation=True,
                    max_length=maxlen, return_tensors="pt")
            h = mdl(**b).last_hidden_state
            mask = b["attention_mask"].unsqueeze(-1).float()
            v = (h * mask).sum(1) / mask.sum(1)
            v = torch.nn.functional.normalize(v, dim=-1)
            out[i:i + len(chunk)] = v.numpy().astype(np.float16)
            if i and i % (batch * 40) == 0:
                print("  embedded %d/%d" % (i, len(texts)), flush=True)
    return out


def _dim(model_name=MODEL):
    if BACKEND == "static":
        return _static().dim
    _tok, mdl, _torch = _encoder(model_name)
    return mdl.config.hidden_size


def build(data=None, model_name=MODEL, block=2048):
    """Embed every signature, resuming from the last flushed block.

    A crash thirty minutes in must not cost the whole index, so the vector
    file is a memmap written block by block and the progress sidecar says
    where to continue.
    """
    data = data or lex.load()
    if data is None:
        raise SystemExit("no declaration index: run premise.py --build first")
    decls = data["decls"][:MAX_DECLS] if MAX_DECLS else data["decls"]
    names = [r[0] for r in decls]
    sigs = [_text(r[1]) for r in decls]
    dim = _dim(model_name)
    done = 0
    if os.path.exists(VEC) and os.path.exists(PROGRESS):
        try:
            with open(PROGRESS, encoding="utf-8") as fh:
                meta = json.load(fh)
            if meta.get("n") == len(sigs) and meta.get("dim") == dim:
                done = int(meta.get("done", 0))
        except (OSError, ValueError):
            done = 0
    mode = "r+" if done else "w+"
    vec = np.lib.format.open_memmap(VEC, mode=mode, dtype=np.float16,
                                    shape=(len(sigs), dim))
    t0 = time.time()
    for i in range(done, len(sigs), block):
        chunk = sigs[i:i + block]
        vec[i:i + len(chunk)] = embed_texts(chunk, model_name=model_name)
        vec.flush()
        with open(PROGRESS, "w", encoding="utf-8") as fh:
            json.dump({"n": len(sigs), "dim": dim, "done": i + len(chunk)}, fh)
        print("EMB-BUILD %d/%d" % (i + len(chunk), len(sigs)), flush=True)
    with open(NAMES, "w", encoding="utf-8") as fh:
        json.dump(names, fh)
    return {"names": names, "vec": vec, "model": model_name,
            "seconds": round(time.time() - t0, 1), "dim": dim,
            "resumed_from": done}


def load():
    if not (os.path.exists(VEC) and os.path.exists(NAMES)):
        return None
    with open(NAMES, encoding="utf-8") as fh:
        names = json.load(fh)
    return {"names": names, "vec": np.load(VEC, mmap_mode="r")}


def retrieve(data, statement, top=5):
    """Top-k declaration names for a goal statement, by cosine."""
    q = embed_texts([_text(goal_text(statement))])[0].astype(np.float32)
    vec = np.asarray(data["vec"], dtype=np.float32)
    sims = vec @ q
    k = min(top, len(sims))
    idx = np.argpartition(-sims, k - 1)[:k]
    idx = idx[np.argsort(-sims[idx])]
    return [{"name": data["names"][int(i)], "score": round(float(sims[i]), 3)}
            for i in idx]


def retrieve_blend(data, statement, top=5, pool=50):
    """Reciprocal-rank fusion of the embedding and the lexical retriever.

    The two disagree in a useful way: the encoder finds the sqrt lemma the
    token scorer misses, and the token scorer finds the pow lemma the
    encoder misses (a generic 'fun x => x ^ n' conclusion is drowned by
    common tokens in a static average). Fusing ranks needs no score
    calibration.
    """
    import premise as lex
    lex_data = lex.load()
    fused = {}
    channels = [retrieve(data, statement, top=pool)]
    if lex_data is not None:
        channels.append(lex.retrieve(lex_data, statement, top=pool))
    for rows in channels:
        for rank, row in enumerate(rows):
            fused[row["name"]] = fused.get(row["name"], 0.0) + 1.0 / (60 + rank)
    best = sorted(fused.items(), key=lambda kv: -kv[1])[:top]
    return [{"name": n, "score": round(s, 4)} for n, s in best]


def eval_recall(data, ks=(1, 3, 5, 10), blend=False):
    hits = {k: 0 for k in ks}
    misses = []
    for statement, gold in lex.EVAL:
        rows = (retrieve_blend(data, statement, top=max(ks)) if blend
                else retrieve(data, statement, top=max(ks)))
        names = [r["name"] for r in rows]
        for k in ks:
            if gold in names[:k]:
                hits[k] += 1
        if gold not in names[:ks[0]]:
            misses.append((statement, gold, names[:5]))
    return {"n": len(lex.EVAL), "hit": hits, "misses": misses}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--build", action="store_true")
    ap.add_argument("--eval", action="store_true")
    ap.add_argument("--query")
    ap.add_argument("--top", type=int, default=10)
    ap.add_argument("--model", default=MODEL)
    args = ap.parse_args()

    if args.build:
        out = build(model_name=args.model)
        print("EMB-BUILD decls %d dim %d seconds %.1f -> %s"
              % (len(out["names"]), out["dim"], out["seconds"], VEC), flush=True)
        return 0
    data = load()
    if data is None:
        print("no embedding index: run premise_emb.py --build", file=sys.stderr)
        return 2
    if args.eval:
        res = eval_recall(data)
        print("embedding recall %s of %d"
              % ({k: "%d/%d" % (v, res["n"]) for k, v in res["hit"].items()},
                 res["n"]), flush=True)
        for statement, gold, got in res["misses"]:
            print("  miss %s | gold %s | got %s"
                  % (statement[:56], gold, ", ".join(got)), flush=True)
    if args.query:
        for row in retrieve(data, args.query, top=args.top):
            print("%-46s %.3f" % (row["name"], row["score"]), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
