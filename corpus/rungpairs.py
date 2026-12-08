"""Build (goal, rung) pairs: pseudocode the model can write in one word.

The branch has established a division of labour it does not like. Search works:
the tactic ladder closes 27/28 of one corpus and the hybrid closes the
lemma-application residue. The model contributes nothing to either - 0 of 6,
0 of 81, 0 of 36, unchanged by three corpora and a repair loop.

The literature's answer is not a better prover but a smaller job for the model.
Draft, Sketch and Prove (arXiv 2210.12283) has the model write a sketch and
leaves proof search to the prover. ReProver (arXiv 2306.15626) finds premise
*names* and substitutes them into templates, and names retrieval as the
bottleneck rather than generation. NanoProof (arXiv 2610.11605) reports the
useful unit of generation is a short tactic, not a file.

So this corpus asks the model for one word from a closed set - the name of a
rung - and ``prover/rungpick.py`` translates that word to a tactic and lets
Lean judge. Nothing the model writes can be a syntax error, because nothing it
writes is syntax. If the model can beat a fixed rung order at choosing the
rung, it has a job; if it cannot, the ladder is the whole system and the honest
place for the model is elsewhere (premise ranking, where the literature puts
it).

Corpus: Mathlib's own proofs, which is the register the toolchain sources
lacked - those are the compiler, so the model learned hash maps and
``TransCmp``. Each declaration contributes its signature up to ``:=`` and the
head tactic of its proof, canonicalised into the vocabulary below. Held out by
a stable hash of the file path, so trained and measured declarations never
share a file.

Only context-free one-shot tactics are in the vocabulary. ``exact L`` and
``rw [L]`` need a lemma name, which is retrieval's job and a different
experiment; admitting them here would mix two measurements.

Usage:
    python corpus/rungpairs.py [--root ~/mathlib4/Mathlib] [--out DIR]
"""

import argparse
import json
import os
import re
import sys
from pathlib import Path

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))
from core import PlainWriter  # noqa: E402

from leancorpus import bucket  # noqa: E402

#: The closed vocabulary: pseudocode token -> the tactic the translator emits.
RUNGS = {
    "RFL": "rfl",
    "DECIDE": "decide",
    "NORMNUM": "norm_num",
    "SIMP": "simp",
    "OMEGA": "omega",
    "RING": "ring",
    "POSITIVITY": "positivity",
    "LINARITH": "linarith",
    "GRIND": "grind",
    "AESOP": "aesop",
}

#: Ladder order for the baseline: cheapest and most likely first.
ORDER = ["RFL", "DECIDE", "NORMNUM", "SIMP", "OMEGA", "RING", "POSITIVITY",
         "LINARITH", "GRIND", "AESOP"]

#: Head tactic as written in Mathlib -> vocabulary token.
HEAD = {
    "rfl": "RFL", "decide": "DECIDE", "dec_trivial": "DECIDE",
    "norm_num": "NORMNUM", "norm_num1": "NORMNUM",
    "simp": "SIMP", "simpa": "SIMP", "simp_all": "SIMP", "simp_rw": "SIMP",
    "omega": "OMEGA", "ring": "RING", "ring_nf": "RING", "noncomm_ring": "RING",
    "positivity": "POSITIVITY",
    "linarith": "LINARITH",
    "grind": "GRIND",
    "aesop": "AESOP",
}

DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\n]*\][ \t]*)*"
    r"(?:(?:private|protected|noncomputable|partial|unsafe)[ \t]+)*"
    r"(?:theorem|lemma)[ \t]+([\w'.]+)", re.M)

MAX_SIG = 380
MAX_SIG_LINES = 8
VAL_PCT = 8


def proof_head(after):
    """The head tactic of the proof that starts at ``after``, canonicalised."""
    text = after.lstrip()
    if not text.startswith("by"):
        return None
    text = text[2:]
    # ``by\n  simp`` and ``by simp`` are the same head.
    m = re.match(r"[\s\[]*([A-Za-z_][\w']*)", text)
    if not m:
        return None
    return HEAD.get(m.group(1))


def namespaces(lines):
    """The namespace stack in force on each line, by a line-level scan.

    Approximate on purpose: ``section`` and ``variable`` context is not
    reconstructed, and every declaration that leans on it fails the gold
    compile and is dropped rather than guessed at.
    """
    stack, out = [], []
    for ln in lines:
        s = ln.strip()
        m = re.match(r"namespace\s+([\w.]+)", s)
        if m:
            stack.append(m.group(1))
        elif re.match(r"^(?:end|omit|section)\b", s) and stack:
            if re.match(r"^end\b", s):
                stack.pop()
        out.append(tuple(stack))
    return out


def signatures(path):
    """Yield (name, signature, rung token, proof head, namespaces) per decl."""
    try:
        text = path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return
    lines = text.split("\n")
    ns = namespaces(lines)
    line_at = []
    pos = 0
    for ln in lines:
        line_at.append(pos)
        pos += len(ln) + 1

    def which_line(offset):
        lo, hi = 0, len(line_at) - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if line_at[mid] <= offset:
                lo = mid
            else:
                hi = mid - 1
        return lo

    for m in DECL_RE.finditer(text):
        start = m.start()
        colon = text.find(":=", m.end())
        if colon < 0 or colon - start > MAX_SIG:
            continue
        sig = text[start:colon]
        if sig.count("\n") > MAX_SIG_LINES or "sorry" in sig:
            continue
        head = proof_head(text[colon + 2:colon + 120])
        if head is None:
            continue
        # Collapse to one line: the prompt is one line per document.
        sig = " ".join(sig.split())
        yield (m.group(1), sig, head, " ".join(text[colon + 2:colon + 40].split()),
               ns[which_line(start)])


def document(name, sig, rung):
    """One corpus document: the goal, then the pseudocode token."""
    return "GOAL %s\nTAC %s\n" % (sig, rung)


def select(items, cap):
    """Cap each rung, so the vocabulary is learnable instead of 91% ``simp``.

    The natural distribution is not the one the model has to solve. ``simp``
    closes nine declarations in ten, so a corpus that mirrors Mathlib teaches
    the word ``SIMP`` and nothing else - which is exactly what the fixed ladder
    already does, and at the front of the order. What is left after ``simp`` is
    the question, so the cap leaves every rung represented without letting one
    of them dominate.
    """
    if not cap:
        return items
    by = {}
    for it in items:
        by.setdefault(it["rung"], []).append(it)
    out = []
    for group in by.values():
        group.sort(key=lambda x: (x["file"], x["name"]))
        out.extend(group[:cap])
    out.sort(key=lambda x: (x["file"], x["name"]))
    return out


def build(root, out, val_pct=VAL_PCT, max_files=None, cap=0):
    files = sorted(Path(root).rglob("*.lean"))
    if max_files:
        files = files[:max_files]
    items = []
    seen = set()
    for path in files:
        rel = str(path.relative_to(root))
        for name, sig, rung, head, ns in signatures(path):
            key = (name, sig)
            if key in seen:
                continue
            seen.add(key)
            items.append({"name": name, "sig": sig, "rung": rung,
                          "head": head, "ns": list(ns), "file": rel})
    train_items = select([it for it in items if bucket(it["file"]) >= val_pct], cap)
    val_items = select([it for it in items if bucket(it["file"]) < val_pct], cap)
    train = PlainWriter(os.path.join(out, "train"))
    val = PlainWriter(os.path.join(out, "val"))
    for it in train_items:
        train.add_doc(document(it["name"], it["sig"], it["rung"]).encode())
    for it in val_items:
        val.add_doc(document(it["name"], it["sig"], it["rung"]).encode())
    items = train_items + val_items
    mt, mv = train.close(), val.close()
    with open(os.path.join(out, "items.jsonl"), "w", encoding="utf-8") as fh:
        for i, it in enumerate(items):
            it["i"] = i
            fh.write(json.dumps(it, ensure_ascii=False) + "\n")
    counts = {}
    for it in items:
        counts[it["rung"]] = counts.get(it["rung"], 0) + 1
    return {"files": len(files), "items": len(items), "by_rung": counts,
            "train": mt, "val": mv}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.path.expanduser("~/mathlib4/Mathlib"))
    ap.add_argument("--out", default="/data/ornith-byte/rungpairs")
    ap.add_argument("--max-files", type=int, default=0)
    ap.add_argument("--cap-per-rung", type=int, default=2500)
    a = ap.parse_args()
    if not os.path.isdir(a.root):
        print("MATHLIB-MISSING %s" % a.root)
        return 2
    s = build(a.root, a.out, max_files=a.max_files or None,
              cap=a.cap_per_rung)
    print("RUNGPAIRS-DONE %s" % json.dumps(s))
    with open(os.path.join(a.out, "items.jsonl"), encoding="utf-8") as fh:
        for _, line in zip(range(3), fh):
            it = json.loads(line)
            print("SAMPLE %s -> %s :: %s" % (it["rung"], it["head"],
                                             it["sig"][:110]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
