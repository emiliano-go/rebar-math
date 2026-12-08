"""Premise pairs: the goal, and the names the proof handed to ``simp``.

The rung corpus measured the wall from one side. Of the eight held-out
declarations a single rung can close, four are ``by grind`` and four hand
``simp`` a lemma *name* - ``simp [mul_sup]``, ``simpa [succ_eq_add_one] using
h``. A rung cannot invent a name, and neither can a translator: the name has
to come from somewhere. ReProver (arXiv 2306.15626) says where - retrieval -
and calls premise selection the bottleneck rather than generation.

So this corpus asks the other question. Each declaration whose proof supplies
names contributes its goal and those names, and ``prover/premiserank.py``
measures two different failures apart: whether retrieval can find the name,
and whether the name, once supplied, closes the goal.

Deliberately not a training corpus yet. A reranker needs negatives as well as
positives, and pairing a goal with every name it does not need is a design
decision to make after the recall numbers say whether ranking is the problem
at all. Writing shards now would freeze that choice before the measurement.

The ``variable`` lines in force at each declaration are captured too. A
declaration re-emitted on its own loses them, and Lean then silently
implicit-binds the free names - ``center (M x N)`` becomes a goal about a fresh
``M`` whose ``simp`` result means nothing. That was measured on the residue:
without the block the statements do not even elaborate.

Usage:
    python corpus/premisepairs.py [--root ~/mathlib4/Mathlib] [--out DIR]
"""

import argparse
import json
import os
import re
import sys
from pathlib import Path

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))
from leancorpus import bucket  # noqa: E402

#: Held out by a stable hash of the file path, as everywhere else in corpus/.
VAL_PCT = 8

DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\n]*\][ \t]*)*"
    r"(?:(?:private|protected|noncomputable|partial|unsafe)[ \t]+)*"
    r"(?:theorem|lemma)[ \t]+([\w'.]+)", re.M)

#: A proof that hands names to a simp-family tactic. The bracket is the list.
SIMP_RE = re.compile(r"\b(simp|simpa|simp_all|simp_rw)\b[ \t]*(?:only[ \t]*)?\[([^\]]*)\]")
#: ``aesop (add simp [a, b])`` names a rule set the same way.
AESOP_RE = re.compile(r"\baesop\b[^\n]{0,40}?\badd[ \t]+simp[ \t]*\[([^\]]*)\]")
#: A ``variable`` line, whose scope ends at the next ``end``.
VAR_RE = re.compile(r"^[ \t]*(?:variable|variables)\b")
NAME_RE = re.compile(r"^[\w.']+$")

MAX_SIG = 380
MAX_SIG_LINES = 8
#: A list longer than this is a simp set, not a premise choice: the method of
#: the rest of the branch is to isolate one capability at a time.
MAX_NAMES = 4


def scope_by_line(lines):
    """The ``variable`` lines and namespaces in force *before* each line.

    Approximate on purpose, like ``rungpairs.namespaces``: a block that is
    reconstructed wrongly produces a declaration that fails the gold compile
    and is dropped, never one that silently measures a different goal.

    Both are needed. The variables carry the binders a statement's free names
    stand for, and the namespace carries the ones it needs without a prefix -
    a proof written inside ``namespace Submodule`` says ``closure``, not
    ``Submodule.closure``, and at top level that is a different name.
    """
    stack, ns_stack, out = [], [], []
    for ln in lines:
        s = ln.strip()
        m = re.match(r"namespace[ \t]+([\w.]+)", s)
        if VAR_RE.match(ln):
            stack.append(ln.rstrip())
        elif m:
            ns_stack.append(m.group(1))
            stack.append(None)
        elif s.startswith("section"):
            stack.append(None)
        elif re.match(r"^end\b", s):
            name = re.match(r"^end[ \t]+([\w.]+)", s)
            if ns_stack and name:
                parts = [p for p in name.group(1).split(".") if p]
                for part in reversed(parts):
                    if ns_stack and ns_stack[-1].split(".")[-1] == part:
                        ns_stack.pop()
            if stack:
                stack.pop()
        out.append(([v for v in stack if v], tuple(ns_stack)))
    return out


def names_in(bracket):
    """The plain identifiers in a bracket list, in order."""
    out = []
    for part in bracket.split(","):
        tok = part.strip()
        if not tok or not NAME_RE.match(tok):
            # ``<-foo``, ``foo at h``, ``Nat.succ_eq_add_one *``: config or a
            # rewrite direction, not a premise this experiment can hand over.
            continue
        out.append(tok)
    return out


def proof_text(after):
    """The proof as written, collapsed to one line and bounded.

    The whole tactic is kept, not just its name list. ``simpa [h] using hq``
    closes a goal by combining a rewrite with a hypothesis, and replaying it
    as ``simp [h]`` throws the combination away - which then reads as the name
    failing to close, a conclusion about the harness rather than about
    premises. Measured that way first: gold names closed 4 of the 32 goals
    bare ``simp`` could not.
    """
    body = after
    cut = len(body)
    for stop in ("\n\n", "\ntheorem", "\nlemma", "\ndef ", "\ninstance",
                 "\n@[", "\nend", "\nnamespace", "\nsection"):
        i = body.find(stop)
        if i >= 0:
            cut = min(cut, i)
    return " ".join(body[:min(cut, 240)].split())


def proof_names(head):
    """(kind, names) when the proof hands names to simp, else (None, [])."""
    m = AESOP_RE.search(head)
    if m:
        return "aesop", names_in(m.group(1))
    m = SIMP_RE.search(head)
    if m:
        return m.group(1), names_in(m.group(2))
    return None, []


def goal_of(sig):
    """The signature without its declaration keyword and name."""
    m = DECL_RE.match(sig)
    return sig[m.end():].strip() if m else ""


def signatures(path):
    """Yield one item per declaration whose proof supplies lemma names."""
    try:
        text = path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return
    lines = text.split("\n")
    scope = scope_by_line(lines)
    line_at, pos = [], 0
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
        head = proof_text(text[colon + 2:])
        kind, names = proof_names(head)
        if kind is None or not names or len(names) > MAX_NAMES:
            continue
        sig = " ".join(sig.split())
        vars_, ns = scope[which_line(start)]
        yield {"name": m.group(1), "sig": sig, "goal": goal_of(sig),
               "gold": names, "kind": kind,
               "head": head, "vars": vars_, "ns": list(ns)}


def build(root, out, val_pct=VAL_PCT, max_files=None):
    files = sorted(Path(root).rglob("*.lean"))
    if max_files:
        files = files[:max_files]
    items, seen = [], set()
    for path in files:
        rel = str(path.relative_to(root))
        for it in signatures(path):
            key = (it["name"], it["sig"])
            if key in seen:
                continue
            seen.add(key)
            it["file"] = rel
            items.append(it)
    items.sort(key=lambda x: (x["file"], x["name"]))
    for i, it in enumerate(items):
        it["i"] = i
        it["held_out"] = bucket(it["file"]) < val_pct
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, "items.jsonl"), "w", encoding="utf-8") as fh:
        for it in items:
            fh.write(json.dumps(it, ensure_ascii=False) + "\n")
    kinds, held = {}, 0
    for it in items:
        kinds[it["kind"]] = kinds.get(it["kind"], 0) + 1
        held += 1 if it["held_out"] else 0
    return {"files": len(files), "items": len(items), "held_out": held,
            "by_kind": kinds,
            "with_vars": sum(1 for it in items if it["vars"])}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.path.expanduser("~/mathlib4/Mathlib"))
    ap.add_argument("--out", default="/data/ornith-byte/premisepairs")
    ap.add_argument("--max-files", type=int, default=0)
    a = ap.parse_args()
    if not os.path.isdir(a.root):
        print("MATHLIB-MISSING %s" % a.root)
        return 2
    s = build(a.root, a.out, max_files=a.max_files or None)
    print("PREMISEPAIRS-DONE %s" % json.dumps(s))
    with open(os.path.join(a.out, "items.jsonl"), encoding="utf-8") as fh:
        for _, line in zip(range(3), fh):
            it = json.loads(line)
            print("SAMPLE %s %s :: %s [%s]"
                  % (it["kind"], it["gold"], it["goal"][:80],
                     "vars" if it["vars"] else "no vars"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
