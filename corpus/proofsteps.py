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

One compile per declaration returns all of its states: the state log is a tactic,
so it sits between the steps of the same ``by`` block, and the statement is
elaborated once instead of once per boundary. An import is the expensive part,
and a declaration costs a statement and its steps rather than their product.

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
#: An ``instance`` is the one context command that is routinely a block.
INSTANCE_RE = re.compile(
    r"^(?:@\[[^\n]*?\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|"
    r"scoped\s+)*instance\b")
#: The same command with its name split out, so the name can be replaced.
INSTANCE_DECL_RE = re.compile(
    r"^(\s*(?:@\[[^\n]*?\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|"
    r"scoped\s+)*instance)(?:\s+[\w.']+)?(\s*):(.*)$")


def deeper(lines, i):
    """Whether the next non-blank line sits deeper than line ``i``.

    Layout, not text, decides where a Lean command ends, so the first line of a
    block is recognisable only by the line under it.
    """
    indent = len(lines[i]) - len(lines[i].lstrip())
    for line in lines[i + 1:]:
        if not line.strip():
            continue
        return (len(line) - len(line.lstrip())) > indent
    return False


def rename_instances(ctx):
    """Context instances under names of their own.

    An ``instance`` command declares a name, and the file it came from is
    imported by the prelude, so lifting it verbatim fails with "has already been
    declared" - the opposite of the missing-instance failure the lift was for.
    A name carries no meaning for typeclass search, which is why replacing it is
    safe and why the alternative, not lifting instances at all, costs rows.
    """
    out = []
    for i, line in enumerate(ctx):
        m = INSTANCE_DECL_RE.match(line)
        if m:
            line = "%s probeInst%d :%s" % (m.group(1), i, m.group(3))
        out.append(line)
    return out

def complete(s, continues=False):
    """Whether a context line stands alone.

    An ``instance`` is the one context command that is routinely a block, and
    lifting the first line of a block is a syntax error on every declaration
    below it - the following line is read as the instance's own term, so the
    failure reads as a broken ``variable`` rather than as a copying mistake.
    A command continues on any line indented deeper than it, which is the layout
    rule Lean itself uses, so the caller passes that in.
    """
    if not INSTANCE_RE.match(s):
        return True
    if continues or s.rstrip().endswith("where"):
        return False
    return (s.count("(") == s.count(")") and s.count("[") == s.count("]")
            and s.count("{") == s.count("}"))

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
#: Steps replayed per declaration. The states are cheap now that they share one
#: elaboration, but the proof still has to run, and a forty-step proof is a
#: minute of elaborator for one declaration's worth of pairs.
MAX_PROBES = 12
MAX_CTX_LINES = 60


def frames(lines):
    """The context commands and namespaces in force on each line.

    A frame is opened by ``section`` or ``namespace`` and closed by ``end``.
    Context commands are collected per frame and concatenated from the root
    outwards, which is the order Lean itself reads them in.
    """
    stack = [{"ns": None, "ctx": []}]
    out = []
    for i, line in enumerate(lines):
        s = line.strip()
        if SECTION_RE.match(s) or NAMESPACE_RE.match(s):
            m = NAMESPACE_RE.match(s)
            stack.append({"ns": m.group(1) if m else None, "ctx": []})
        elif END_RE.match(s) and len(stack) > 1:
            stack.pop()
        elif CONTEXT_RE.match(s) and complete(s, deeper(lines, i)):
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
               "ctx": rename_instances(list(ctx)), "steps": steps}


def probe_source(decl, prelude=None):
    """One declaration, its steps separated by a state log.

    The boundary-at-a-time version elaborated the statement once per boundary,
    which made a twelve-step proof twelve statements - the square that kept the
    corpus at a hundred pairs. A log is a tactic, so it can sit between the steps
    of the same ``by`` block: the statement is elaborated once, each step runs
    once, and the states fall out in order.

    Returns the source and, for each state, the line its log call sits on. That
    line is what tells an error the log could reach from one it could not.
    """
    steps = decl["steps"][:MAX_PROBES]
    head = steprun.rename(steprun.bare_statement(decl["sig"]), "probe_state")
    # One element per line: the macro is a block and a mark computed against
    # element positions would point into it rather than past it.
    out = (prelude or steprun.DEFAULT_PRELUDE).rstrip("\n").split("\n")
    out.extend(steprun.STEP_MACRO.strip("\n").split("\n"))
    out.extend(decl["ctx"])
    for name in decl["ns"]:
        out.append("namespace %s" % name)
    out.append(head + " := by")
    marks = [len(out) + 1]
    out.append('  STEPLOG "s0" [skip]')
    for i, step in enumerate(steps):
        for line in step.split("\n"):
            out.append("  " + line)
        marks.append(len(out) + 1)
        out.append('  STEPLOG "s%d" [skip]' % (i + 1))
    for name in reversed(decl["ns"]):
        out.append("end %s" % name)
    return "\n".join(out) + "\n", marks


def probe_states(raw, marks):
    """The state at each log call, cut where an error reached past one.

    An error above a log call means the steps that log follows did not run, so
    the state it would have described never existed. An error below the last
    call is somebody else's problem - a stray ``end``, a declaration that comes
    after this one - and leaves the states in front of it intact.
    """
    seen, closed, errors = {}, set(), []
    buf = tag = None
    for line in raw.splitlines():
        hit = steprun.CLOSED_RE.search(line)
        if hit:
            closed.add(hit.group("tag"))
            continue
        opened = steprun.OPEN_RE.search(line)
        if opened:
            tag = opened.group("tag")
            buf = [opened.group("body")]
        elif buf is not None:
            buf.append(line)
        if buf is not None and steprun.END in line:
            text = "\n".join(buf)
            seen.setdefault(tag, []).append(
                text[:text.rindex(steprun.END)].strip())
            buf, tag = None, None
            continue
        err = steprun.ERROR_RE.match(line)
        if err and err.group("msg").strip() != steprun.OPEN_GOALS:
            errors.append((int(err.group("line")), err.group("msg")))
    out = []
    for i, line in enumerate(marks):
        bad = [msg for at, msg in errors if at <= line]
        if bad:
            out.append({"goals": [], "closed": False, "error": bad[0]})
            break
        name = "s%d" % i
        out.append({"goals": seen.get(name, []), "closed": name in closed,
                    "error": None})
    return out


def pairs_from(decl, states):
    """The (state, next step) pairs a replayed declaration supports.

    A state contributes only when Lean reported goals for it and the proof had
    not already finished: a state with no goals leaves nothing to predict, and
    one an error cut off never held a state the next step saw.
    """
    rows = []
    steps = decl["steps"][:MAX_PROBES]
    for i, state in enumerate(states):
        if i >= len(steps):
            break
        if state.get("error") or state["closed"] or not state["goals"]:
            break
        rows.append({"decl": decl["name"], "file": decl["file"], "i": i,
                     "goals": len(state["goals"]), "state": state["goals"][0],
                     "all_goals": state["goals"], "step": steps[i]})
    return rows


def replay(decl, project=None, timeout=180, prelude=None):
    """Compile one declaration and keep the state between each pair of steps."""
    source, marks = probe_source(decl, prelude)
    got = leancheck.compile_lean(
        source, project=project if project is not None
        else leancheck.default_project(), timeout=timeout)
    states = probe_states(got["raw"], marks)
    first = states[0] if states else None
    return {"rows": pairs_from(decl, states), "seconds": got["seconds"],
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


def split_files(rows, val_pct=VAL_PCT):
    """The files whose pairs are held out.

    Held out by file rather than by document, because two steps of one
    declaration share the state between them. But a hash threshold over
    filenames is the wrong stopping rule when the pairs per file are uneven: on
    this corpus it sent eight files to val carrying eight pairs, and the
    held-out number was measured on ten windows of text. The files are still
    chosen whole and still in a stable order; only the stop changed, so that the
    held-out share is the share of pairs rather than of filenames.
    """
    per_file = {}
    for row in rows:
        per_file[row["file"]] = per_file.get(row["file"], 0) + 1
    total = sum(per_file.values())
    want = max(1, int(round(total * val_pct / 100.0)))
    held, held_pairs = set(), 0
    for name in sorted(per_file, key=bucket):
        if held_pairs >= want:
            break
        held.add(name)
        held_pairs += per_file[name]
    return held


def write_corpus(out, rows, val_pct=VAL_PCT):
    """Write the pairs, the split, and the two training directories."""
    os.makedirs(out, exist_ok=True)
    held = split_files(rows, val_pct)
    train_rows = [r for r in rows if r["file"] not in held]
    val_rows = [r for r in rows if r["file"] in held]
    with open(os.path.join(out, "pairs.jsonl"), "w", encoding="utf-8") as fh:
        for i, row in enumerate(rows):
            row = dict(row)
            row["i_pair"] = i
            row["split"] = "val" if row["file"] in held else "train"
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
