"""Build a Lean byte corpus from the sources the toolchain ships.

The branch measured the model writing no compiling proof at all: 24
statements, 81 attempts, 0 compile, and the diagnostics it fed back changed
nothing. The codegen branch's lesson was that a result like that can be the
corpus rather than the machine -- given code, byte cross-entropy fell from
5.40 to 0.687 and the model continued files it had never seen.

So the same recipe with Lean as the corpus: no Mathlib, no invented data,
just the sources in the elan toolchain (`Init`, `Std`, the `Lean` compiler
itself, ~35 MB), split by file with a stable hash so held-out files are never
trained on, and cut into document-sized chunks so that document boundaries
stay frequent and a continuation prompt has real context above it.

Run: python corpus/leancorpus.py [--src DIR] [--out DIR]
"""

import argparse
import hashlib
import re
import subprocess
import os
import sys
from pathlib import Path

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))
from core import PlainWriter  # noqa: E402

VAL_PCT = 8
CHUNK = 1000


def toolchain_sources():
    """The ``src/lean`` of the toolchain the oracle actually compiles with.

    A corpus from a newer toolchain teaches syntax the installed compiler
    rejects -- 4.37 sources open every file with ``module``, which 4.36 has
    never heard of -- so the compiler's own version picks the directory, and
    only a machine with no matching toolchain falls back to the largest.
    """
    base = Path(os.path.expanduser("~/.elan/toolchains"))
    lean = Path(os.path.expanduser("~/.elan/bin/lean"))
    want = None
    if lean.exists():
        out = subprocess.run([str(lean), "--version"], capture_output=True,
                             text=True)
        m = re.search(r"version (\d+\.\d+\.\d+)", out.stdout)
        if m:
            want = base / ("leanprover--lean4---v" + m.group(1)) / "src" / "lean"
    if want is not None and want.is_dir():
        return want
    best, best_n = None, -1
    for d in sorted(base.glob("*/src/lean")):
        if not d.is_dir():
            continue
        n = sum(1 for _ in d.rglob("*.lean"))
        if n > best_n:
            best, best_n = d, n
    return best


def chunks(path, size):
    """The file in ``size``-byte pieces, cut at a line boundary."""
    data = path.read_bytes()
    start = 0
    while start < len(data):
        end = min(len(data), start + size)
        if end < len(data):
            cut = data.rfind(b"\n", start, end)
            if cut > start:
                end = cut + 1
        piece = data[start:end]
        if piece.strip():
            yield piece
        start = end


def bucket(rel):
    """A stable 0-99 bucket for one path: the split must not move between runs."""
    return int(hashlib.sha1(rel.encode()).hexdigest()[:8], 16) % 100


def build(src, out, val_pct=VAL_PCT, chunk=CHUNK):
    files = sorted(src.rglob("*.lean"))
    if not files:
        raise SystemExit("no .lean files under %s" % src)
    tw = PlainWriter(os.path.join(out, "train"))
    vw = PlainWriter(os.path.join(out, "val"))
    n_train = n_val = 0
    for path in files:
        rel = str(path.relative_to(src))
        to_val = bucket(rel) < val_pct
        if to_val:
            n_val += 1
        else:
            n_train += 1
        writer = vw if to_val else tw
        for piece in chunks(path, chunk):
            writer.add_doc(piece)
    return {"src": str(src), "out": out, "files": len(files),
            "train_files": n_train, "val_files": n_val,
            "train": tw.close(), "val": vw.close()}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", default=None,
                    help="a directory of .lean files; default the toolchain's")
    ap.add_argument("--out", default=os.environ.get(
        "REBAR_LEAN_CORPUS", "/data/ornith-byte/lean"))
    ap.add_argument("--val-pct", type=int, default=VAL_PCT)
    ap.add_argument("--chunk", type=int, default=CHUNK)
    a = ap.parse_args()

    src = Path(a.src) if a.src else toolchain_sources()
    if src is None or not Path(src).is_dir():
        raise SystemExit("no toolchain sources; pass --src")
    summary = build(Path(src), a.out, a.val_pct, a.chunk)
    print("LEANCORPUS " + str(summary))

    sample_dir = os.path.join(a.out, "train")
    shard = sorted(n for n in os.listdir(sample_dir)
                   if n.startswith("shard-"))[0]
    data = open(os.path.join(sample_dir, shard, "symbols.u16"), "rb").read(320)
    print("SHARD %s" % shard)
    print("SAMPLE %r" % bytes(ord("?") if b >= 256 else b for b in data[::2]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
