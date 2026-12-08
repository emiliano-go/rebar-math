"""Build (state, step) pairs by replaying Mathlib's proofs one step at a time.

The branch knows what the model should be asked for and it is not a word. The
rung vocabulary closed 320 of 320 with a legal word and no ranking, because a
rung is a tactic without premises and ``simp`` closes nine goals in ten. What
the residue needs is a *step*: a tactic that names a lemma, a hypothesis, a
constructor, or an induction case, chosen against a state that Lean produced.

So the corpus unit is the state. Mathlib's own proof of a declaration is a
sequence of steps and, at every boundary between them, Lean holds a set of
goals. Replaying the prefix and asking the compiler for those goals gives the
pair (state, next step) without inventing either half.

Replaying is what makes the pairs sound, and it is also what the earlier corpus
got wrong: a declaration cut out of its file loses the ``variable`` block and
the ``open`` commands it leaned on, so its statement no longer elaborates and
every downstream measurement is against a problem that does not exist. The
context is therefore reconstructed from the frames around the declaration and
then *checked* - a declaration whose first replay errors is dropped, and the
drop is counted rather than hidden.

One compile per declaration returns all of its states, because each boundary is
its own probe inside the same file: an import is the expensive part and this
pays it once.

Usage:
    python corpus/proofsteps.py [--root ~/mathlib4/Mathlib] [--out DIR]
"""

import argparse
import json
import os
import re
import sys
from pathlib import Path

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "prover"))
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))

import leancheck  # noqa: E402
import steprun  # noqa: E402
from rungpairs import DECL_RE  # noqa: E402
from leancorpus import bucket  # noqa: E402

#: Percent of files held out for validation, by stable hash of the path.
VAL_PCT = 8

#: Commands whose effect reaches the declarations that follow them. A
#: declaration lifted out of the file has to carry these or it means something
#: else, and ``section``/``namespace`` are tracked separately because they also
#: decide which names are even in scope.
CONTEXT_RE = re.compile(
    r"^(?:variable|universe|open|include|omit|set_option|local\s+instance|"
    r"local\s+notation|attribute|noncomputable\s+section|scoped\s+notation)\b")
SECTION_RE = re.compile(r"^section(?:\s+([\w.]+))?\s*$")
NAMESPACE_RE = re.compile(r"^namespace\s+([\w.]+)\s*$")
END_RE = re.compile(r"^end(?:\s+([\w.]+))?\s*$")
MAX_DECLS = 400
MAX_STEPS = 24
#: A one-step proof has no boundary, so it cannot contribute a (state, step)
#: pair. Most of Mathlib's map lemmas are ``:= by simp``, and filtering them out
#: before the compile is the difference between a corpus scan and a compile of
#: nothing but one-liners.
MIN_STEPS = 3
#: Boundaries are probed independently, so a twenty-step proof becomes twenty
#: declarations that each re-elaborate the same statement: the price of a
#: declaration grows with the square of its step count. Ten boundaries bound it,
#: and they are the states a search would actually stand on.
MAX_PROBES = 10
MAX_CTX_LINES = 60


def frames(lines):
    """The context commands and namespaces in force on each line.

    A frame is opened by ``section`` or ``namespace`` and closed by ``end``.
    Context commands are collected per frame and concatenated from the root
    outwards, which is the order Lean itself reads them in.
    """
    stack = [{"ns": None, "ctx": []}]
    out = []
    for line in lines:
        s = line.strip()
        if SECTION_RE.match(s) or NAMESPACE_RE.match(s):
            m = NAMESPACE_RE.match(s)
            stack.append({"ns": m.group(1) if m else None, "ctx": []})
        elif END_RE.match(s) and len(stack) > 1:
            stack.pop()
        elif CONTEXT_RE.match(s):
            stack[-1]["ctx"].append(s)
        names = [f["ns"] for f in stack if f["ns"]]
        ctx = [c for f in stack for c in f["ctx"]]
        out.append((tuple(names), tuple(ctx)))
    return out


def split_steps(after):
    """The proof's steps, each a tactic at the indentation the proof opened at.

    A step is a line at the proof's base indentation plus everything deeper,
    which keeps a bulleted or multi-line tactic whole. A proof that opens with
    its tactic on the ``by`` line (``:= by simp``) contributes that as a step of
    its own. Splitting is approximate and every pair is checked by the compiler,
    so a mis-split step costs yield rather than correctness.
    """
    text = after.lstrip()
    if not text.startswith("by"):
        return []
    parts = text[2:].split("\n")
    first, rest = parts[0], parts[1:]
    steps = []
    if first.strip():
        steps.append([first.strip()])
    base = None
    for line in rest:
        if not line.strip():
            continue
        indent = len(line) - len(line.lstrip())
        if base is None:
            base = indent
        if indent < base:
            break
        # A bullet or a named case sits at the same indentation as the step it
        # belongs to and is part of that step, not a step of its own: Lean reads
        # ``induction n with | zero => .. | succ ..`` as one tactic.
        continues = line.lstrip().startswith(("|", "\u00b7", "case ", "next "))
        if (indent == base and not continues) or not steps:
            steps.append([line])
        else:
            steps[-1].append(line)
    if base is None:
        return [s[0] for s in steps]
    return ["\n".join(ln[base:] if ln[:base].strip() == "" else ln.lstrip()
                      for ln in group) for group in steps]


def declarations(path):
    """Yield each declaration in a file with its context and its steps."""
    try:
        text = path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return
    lines = text.split("\n")
    at = frames(lines)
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
        colon = text.find(":=", m.end())
        if colon < 0:
            continue
        sig = " ".join(text[m.start():colon].split())
        if "sorry" in sig or "admit" in sig:
            continue
        steps = split_steps(text[colon + 2:])
        if len(steps) < MIN_STEPS or len(steps) > MAX_STEPS:
            continue
        names, ctx = at[which_line(m.start())]
        if len(ctx) > MAX_CTX_LINES:
            continue
        yield {"name": m.group(1), "sig": sig, "ns": list(names),
               "ctx": list(ctx), "steps": steps}


def cases_for(decl, upto=None):
    """One probe per step boundary: the prefix applied, then log the goals.

    A probe is an independent declaration, so a step that fails to replay does
    not disturb the boundaries before it - which is what lets a mis-split step
    stop a declaration partway instead of discarding it.
    """
    steps = decl["steps"] if upto is None else decl["steps"][:upto]
    out = []
    for i in range(min(len(steps), MAX_PROBES)):
        out.append({"tag": "p%d" % i, "statement": decl["sig"],
                    "path": steps[:i], "step": "skip", "ns": decl["ns"]})
    return out


def pairs_from(decl, result):
    """The (state, next step) pairs a replayed declaration supports.

    A boundary contributes only when Lean reported goals for it and no error:
    an error means the context or the split was wrong at that point, so the
    state it would have produced is not one the next step ever saw. A boundary
    that closed leaves nothing to predict and contributes nothing.
    """
    rows = []
    steps = decl["steps"]
    by_tag = {case["tag"]: case for case in result["cases"]}
    for i in range(len(steps) - 1):
        case = by_tag.get("p%d" % i)
        if not case or case["error"] or case["closed"]:
            break
        goals = case["goals"]
        if not goals:
            break
        rows.append({"decl": decl["name"], "file": decl["file"], "i": i,
                     "goals": len(goals), "state": goals[0],
                     "all_goals": goals, "step": steps[i],
                     "next": steps[i + 1]})
    return rows


def replay(decl, project=None, timeout=180, prelude=None):
    """Compile every boundary of one declaration into a state."""
    cases = cases_for(decl)
    if not cases:
        return {"rows": [], "seconds": 0.0, "elaborated": False}
    proof = (prelude or steprun.DEFAULT_PRELUDE) + "".join(
        line + "\n" for line in decl["ctx"])
    got = steprun.run_steps(cases, project=project, timeout=timeout,
                            prelude=proof)
    first = got["cases"][0] if got["cases"] else None
    return {"rows": pairs_from(decl, got), "seconds": got["seconds"],
            "elaborated": bool(first and not first["error"]),
            "error": (first or {}).get("error")}


def document(row):
    """One training document: the state, then the step it wanted."""
    return "STATE %s\nSTEP %s\n" % (" ".join(row["state"].split()),
                                    " ".join(row["step"].split()))


def build(root, out, limit=MAX_DECLS, files=0, project=None, timeout=180,
          progress=None, val_pct=VAL_PCT, shard=0, shards=1):
    """Replay declarations until ``limit`` of them produce a pair."""
    paths = sorted(Path(root).rglob("*.lean"))
    # Sharding is by the file's own bucket, so two shards never open the same
    # file and the merge sees each declaration once.
    if shards > 1:
        paths = [p for p in paths
                 if bucket(str(p.relative_to(root))) % shards == shard]
    if files:
        paths = paths[:files]
    rows, kept, tried, broken = [], 0, 0, 0
    seen = set()
    for path in paths:
        rel = str(path.relative_to(root))
        for decl in declarations(path):
            if kept >= limit:
                break
            if decl["name"] in seen:
                continue
            seen.add(decl["name"])
            decl["file"] = rel
            tried += 1
            got = replay(decl, project=project, timeout=timeout)
            if not got["elaborated"]:
                broken += 1
                if progress:
                    progress("DROP %-40s %s" % (decl["name"][:40],
                                                (got["error"] or "")[:60]))
                continue
            if got["rows"]:
                kept += 1
                rows.extend(got["rows"])
                if progress:
                    progress("KEEP %-40s steps=%d pairs=%d"
                             % (decl["name"][:40], len(decl["steps"]),
                                len(got["rows"])))
            else:
                broken += 1
                if progress:
                    progress("SHORT %-40s steps=%d"
                             % (decl["name"][:40], len(decl["steps"])))
        if kept >= limit:
            break
    return dict(write_corpus(out, rows, val_pct), decls_kept=kept,
                decls_tried=tried, decls_dropped=broken,
                goals_mean=round(sum(r["goals"] for r in rows) /
                                 max(1, len(rows)), 2))


def write_corpus(out, rows, val_pct=VAL_PCT):
    """Write the pairs, the split, and the two training directories."""
    os.makedirs(out, exist_ok=True)
    # Held out by a stable hash of the file, the same convention the rung corpus
    # uses. Two steps of one declaration share the state between them, so
    # splitting by document would put a step in training and its own next step
    # in the held-out half.
    train_rows = [r for r in rows if bucket(r["file"]) >= val_pct]
    val_rows = [r for r in rows if bucket(r["file"]) < val_pct]
    with open(os.path.join(out, "pairs.jsonl"), "w", encoding="utf-8") as fh:
        for i, row in enumerate(rows):
            row = dict(row)
            row["i_pair"] = i
            row["split"] = ("val" if bucket(row["file"]) < val_pct
                            else "train")
            fh.write(json.dumps(row, ensure_ascii=False) + "\n")
    from core import PlainWriter
    sizes = {}
    for name, group in (("train", train_rows), ("val", val_rows)):
        writer = PlainWriter(os.path.join(out, name))
        for row in group:
            writer.add_doc(document(row).encode())
        sizes[name] = writer.close()
    return {"pairs": len(rows), "train_pairs": len(train_rows),
            "val_pairs": len(val_rows), "bytes": sizes}


def merge(out):
    """Fold the shard corpora into one, splitting once across all of them.

    Sharding spends the wall clock on compiles instead of waiting on them, and
    the split has to be decided once over the whole set: a shard that wrote its
    own split would put the same file on different sides in different shards.
    """
    rows, seen = [], set()
    for name in sorted(os.listdir(out)):
        path = os.path.join(out, name, "pairs.jsonl")
        if not name.startswith("shard-") or not os.path.exists(path):
            continue
        with open(path, encoding="utf-8") as fh:
            for line in fh:
                row = json.loads(line)
                key = (row["decl"], row["i"])
                if key in seen:
                    continue
                seen.add(key)
                rows.append(row)
    rows.sort(key=lambda r: (r["file"], r["decl"], r["i"]))
    return write_corpus(out, rows)


def main():
    global MIN_STEPS
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.path.expanduser("~/mathlib4/Mathlib"))
    ap.add_argument("--out", default="/data/ornith-byte/proofsteps")
    ap.add_argument("--limit", type=int, default=MAX_DECLS)
    ap.add_argument("--files", type=int, default=0)
    ap.add_argument("--min-steps", type=int, default=MIN_STEPS)
    ap.add_argument("--val-pct", type=int, default=VAL_PCT)
    ap.add_argument("--timeout", type=int, default=180)
    ap.add_argument("--shard", type=int, default=0)
    ap.add_argument("--shards", type=int, default=1)
    ap.add_argument("--merge", default=None,
                    help="merge the shard corpora under this path, then stop")
    ap.add_argument("--quiet", action="store_true")
    a = ap.parse_args()
    MIN_STEPS = a.min_steps
    if a.merge:
        print("PROOFSTEPS-MERGE %s" % json.dumps(merge(a.merge)), flush=True)
        return 0
    if not os.path.isdir(a.root):
        print("MATHLIB-MISSING %s" % a.root)
        return 2
    say = None if a.quiet else (lambda msg: print(msg, flush=True))
    out = a.out if a.shards == 1 else os.path.join(a.out,
                                                   "shard-%d" % a.shard)
    s = build(a.root, out, limit=a.limit, files=a.files, timeout=a.timeout,
              progress=say, val_pct=a.val_pct, shard=a.shard, shards=a.shards)
    print("PROOFSTEPS-DONE %s" % json.dumps(s))
    path = os.path.join(out, "pairs.jsonl")
    with open(path, encoding="utf-8") as fh:
        for _, line in zip(range(2), fh):
            row = json.loads(line)
            print("SAMPLE %s step=%r goals=%d" % (
                row["decl"], row["step"][:60], row["goals"]))
            print("  state %s" % " ".join(row["state"].split())[:150])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
