"""Option B: the copy path opened onto a corpus of proven Lean.

``core.decode`` hands the gate a ``ByteIndex`` built from the prompt alone, so
the only bytes the gate can copy are the statement and Lean's own diagnostics.
The code branch measured its best numbers with the index prefilled from the
target repository (``ByteIndexV2`` + ``prefill_v2``); this is the same move
for Lean: same ``ByteIndex``, same gate, same decoder - only the page changes.

Two questions, measured separately, because they fail differently:

  * retrieval - for a statement's own trailing bytes, does the book hold a
    proof-shaped continuation at all? ``probe``/``coverage`` answer it with no
    generation; ``walk`` checks the index can serve a page it certainly has.
  * use - does a book of proofs move the pass rate off zero? That is
    ``mathrepair --openbook``, same loop, one flag.

Prefilling is model-light: ``pack_keys`` supplies the 8-gram hash and nothing
else. Storage follows ``copyfix2.stream_hits`` exactly - key at position p
covers the trailing 8 bytes, value is byte p+1, positions below 7 keep the
sentinel - so a prefilled table is indistinguishable from one the streaming
decoder built itself.

Usage:
    python openbook.py [--golds 1] [--mathlib PATH]
                       [--out research/results/openbook]
"""

import argparse
import json
import os
import sys
import time

import torch

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "corpus"))
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))

import mathbook  # noqa: E402
import mathcomplex  # noqa: E402
import mathdata  # noqa: E402
from core import load_model  # noqa: E402  (also puts the core on sys.path)
from copyfix2 import ByteIndex  # noqa: E402
from rebar_paths import ckpt, mathlib_project  # noqa: E402

CHUNK = 2048          # bytes per prefill pass; position < 7 is skipped
OVERLAP = 8           # one full key of context between chunks


def _all_items():
    return (list(mathdata.ITEMS) + list(mathbook.LEAN_ITEMS)
            + list(mathcomplex.items()))


def gold_blob(items=None):
    """Every gold proof rendered exactly as an attempt would be written.

    This is the upper bound of option B: the exact page an attempt needs is
    in the book, in the same shape the decoder emits.
    """
    parts = []
    for it in (items if items is not None else _all_items()):
        parts.append(it.get("prelude", ""))
        parts.append(it["statement"])
        parts.append(" := ")
        parts.append(it["gold"])
        parts.append("\n")
    return "".join(parts)


def lean_blob(dirs, cap_mb=6, max_files=400):
    """Concatenate real ``.lean`` sources: the book a Lean user actually has."""
    files = []
    for d in dirs:
        for root, _dirs, names in os.walk(d):
            for n in sorted(names):
                if n.endswith(".lean"):
                    files.append(os.path.join(root, n))
                    if len(files) >= max_files:
                        break
            if len(files) >= max_files:
                break
        if len(files) >= max_files:
            break
    cap = cap_mb * 1024 * 1024
    parts, total, used = [], 0, 0
    for path in files:
        try:
            with open(path, "r", encoding="utf-8", errors="replace") as fh:
                text = fh.read()
        except OSError:
            continue
        if total + len(text) > cap:
            break
        parts.append(text if text.endswith("\n") else text + "\n")
        total += len(text)
        used += 1
    return "".join(parts), {"files": used, "bytes": total, "cap_mb": cap_mb}


def build_index(model, blob, table_bits=20):
    """Prefill a ``ByteIndex`` over ``blob``: n-gram key -> next byte.

    ``n`` is the model's ``key_order`` (8 by default, 16 for the specific
    keys ``pack_keys`` documents as the ambiguity fix): the sentinel head
    positions are skipped, so a prefilled table matches what the streaming
    decoder would have stored byte for byte.
    """
    dev = next(model.parameters()).device
    k = int(getattr(model, "key_order", 8))
    bidx = ByteIndex(table_bits=table_bits, device=str(dev))
    ids = torch.tensor(list(blob.encode("utf-8")), dtype=torch.long, device=dev)
    stored = 0
    t0 = time.time()
    for start in range(0, max(ids.numel() - OVERLAP, 1), CHUNK):
        seg = ids[start:start + CHUNK + OVERLAP]
        if seg.numel() < k + 3:
            break
        keys = model.pack_keys(seg[None])[0]
        lo, hi = k - 1, seg.numel() - 1
        if hi > lo:
            bidx.store(keys[lo:hi], seg[lo + 1:hi + 1])
            stored += hi - lo
    return bidx, {"bytes": int(ids.numel()), "stored": stored,
                  "slots": bidx.size, "key_order": k,
                  "seconds": round(time.time() - t0, 1)}


def probe(model, bidx, text):
    """Ask the book what follows these bytes."""
    dev = next(model.parameters()).device
    k = int(getattr(model, "key_order", 8))
    ids = torch.tensor(list(text.encode("utf-8")), dtype=torch.long, device=dev)
    if ids.numel() < k:
        return {"hit": False, "why": "shorter than one key"}
    keys = model.pack_keys(ids[None])[0]
    nb, hit = bidx.retrieve(keys[-1:])
    b = int(nb[0])
    ch = chr(b) if 32 <= b < 127 else "\\x%02x" % b
    return {"hit": bool(float(hit[0]) > 0), "byte": b, "char": ch}


def walk(model, bidx, prefix, expect, n=32):
    """Serve a page the book certainly holds; count bytes it gets right."""
    text, matched = prefix, 0
    for i in range(min(n, len(expect))):
        p = probe(model, bidx, text)
        if not p["hit"] or p["byte"] != ord(expect[i]):
            break
        text += expect[i]
        matched += 1
    return {"matched": matched, "of": min(n, len(expect))}


def coverage(model, bidx, items):
    """Retrieval reachability for the bytes an attempt starts from."""
    rows = {}
    for it in items:
        prompt = it.get("prelude", "") + it["statement"] + " :="
        rows[it["id"]] = probe(model, bidx, prompt)
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ckpt", default=ckpt())
    ap.add_argument("--mathlib", default=(
        os.path.join(mathlib_project(), "Mathlib") if mathlib_project()
        else ""))
    ap.add_argument("--out", default=os.path.join(os.path.dirname(HERE), "research", "results", "openbook"))
    args = ap.parse_args()

    model, _ck = load_model(args.ckpt, dev="cpu")
    items = _all_items()
    os.makedirs(args.out, exist_ok=True)
    report = {"items": len(items)}

    # 1. the gold book: the exact page is present, in the emitted shape
    gbidx, ginfo = build_index(model, gold_blob(items))
    report["gold_book"] = ginfo
    report["gold_coverage"] = coverage(model, gbidx, items)
    walks = []
    for it in items[:6]:
        prefix = it.get("prelude", "") + it["statement"] + " := "
        w = walk(model, gbidx, prefix, it["gold"], n=24)
        walks.append({"id": it["id"], "matched": w["matched"], "of": w["of"]})
    report["gold_walk"] = walks

    # 2. the real book: Mathlib's own proofs, no page for our statements
    blob, info = lean_blob([args.mathlib])
    mbidx, minfo = build_index(model, blob)
    report["mathlib_book"] = dict(minfo, **info)
    report["mathlib_coverage"] = coverage(model, mbidx, items)

    def hits(rows):
        return sum(1 for v in rows.values() if v["hit"])

    report["summary"] = {
        "gold_coverage_hits": hits(report["gold_coverage"]),
        "gold_walk_matched": sum(w["matched"] for w in walks),
        "mathlib_coverage_hits": hits(report["mathlib_coverage"]),
        "items": len(items),
    }
    with open(os.path.join(args.out, "probe.json"), "w") as fh:
        json.dump(report, fh, indent=2)
    print("OPENBOOK " + json.dumps(report["summary"]))
    print("GOLD-BOOK " + json.dumps(ginfo))
    print("MATHLIB-BOOK " + json.dumps(dict(minfo, **info)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
