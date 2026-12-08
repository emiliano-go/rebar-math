"""Run a frontier of one-step candidates in a single Lean compile.

The harness so far had one unit: a statement in, one tactic out, the compiler
judging a whole proof. That unit cannot be an induction, and the residue
measurements said so three times - a better tactic word did not help, better
premises did not help, and their ranking did not help either.

The missing object is the state: after a tactic runs, Lean holds the goals that
remain, and those are the problem the next step has to solve. Every system that
works on hard proofs reads them instead of predicting them (GPT-f, BFS-Prover,
Hilbert). This module makes them readable here: a tactic macro that logs the
goal state after a step, and a batcher that puts a whole frontier of candidates
into one file, so an expansion costs one import rather than one per candidate.

The macro logs through ``ppGoal``, which prints the local context and the
target, so a child state arrives with its hypotheses and is a complete problem
for the next step.

Attribution is by tag, not by line. Lean reports a ``logInfo`` at the position
of the call inside the macro body, not at the call site, so a log carries the
tag it was given (``STEPLOG "c7" [...]``) and parsing needs no position
arithmetic. Diagnostics keep their file:line prefix and are mapped to the case
whose span contains that line, which is how a failed step is told apart from a
step that merely left goals open.

Usage:
    python steprun.py            # the gate: the odd-numbers declaration
"""

import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))

import leancheck  # noqa: E402

STEP_MACRO = """
open Lean Elab Meta Tactic

elab "STEPLOG" tag:str "[" t:Lean.Parser.Tactic.tacticSeq "]" : tactic => do
  evalTactic t
  let gs ← getGoals
  if gs.isEmpty then
    logInfo m!"CLOSEDLOG {tag}"
  else
    let msgs ← gs.mapM fun g => ppGoal g
    for m in msgs do
      logInfo m!"STATELOG {tag} {m} ENDSTATELOG"
"""

# A declaration is renamed whichever keyword introduces it. A ``lemma`` left
# under its Mathlib name collides with the one the import already defines, and
# the collision reads as a failed step.
NAME_RE = re.compile(r"^(?:theorem|lemma)\s+[A-Za-z_][A-Za-z0-9_'.]*", re.M)
# A declaration from Mathlib may carry attributes and modifiers, and both matter
# here: the rename has to reach past them, and a copy that kept ``@[simp]``
# would change the environment the next probe compiles in.
RENAME_RE = re.compile(
    r"^(?P<attrs>(?:@\[[^\n]*\][ \t]*)*)"
    r"(?P<mods>(?:(?:private|protected|noncomputable|partial|unsafe)[ \t]+)*)"
    r"(?P<kw>theorem|lemma)[ \t]+[A-Za-z_][A-Za-z0-9_'.]*", re.M)


def rename(statement, name):
    """The declaration under a fresh name, with its attributes taken off."""
    def sub(m):
        return "%s%s %s" % (m.group("mods"), m.group("kw"), name)
    out, n = RENAME_RE.subn(sub, statement, count=1)
    return out if n else statement
# Lean writes two shapes: ``path:1:2: error: msg`` and
# ``path:1:2: error(code): msg``. The second was being dropped, which made a
# failed step read as a step that merely left goals open - the exact way a
# search learns to trust nonsense.
ERROR_RE = re.compile(
    r"^(?P<file>.*?):(?P<line>\d+):\d+: error(?:\((?P<code>[^)]*)\))?: (?P<msg>.*)$")
# A logInfo written from inside a macro arrives bare: Lean does not prefix the
# position of the call site, so the tag carried in the message is what
# attributes it, and the tag is interpolated with its quotes still on.
OPEN_RE = re.compile(r'STATELOG "?(?P<tag>[A-Za-z0-9_]+)"? ?(?P<body>.*)$')
CLOSED_RE = re.compile(r'CLOSEDLOG "?(?P<tag>[A-Za-z0-9_]+)"?')
END = "ENDSTATELOG"
# A probe that leaves goals open is the normal case, not a failure: Lean calls
# any proof that finishes with goals remaining "unsolved goals". The goal list
# is the answer, so this diagnostic carries no information.
OPEN_GOALS = "unsolved goals"
# Hypotheses Lean introduced by itself are named with a dagger and cannot be
# written in a tactic (parsing them back is "expected token"), so they are
# counted rather than referred to, and ``rename_i`` gives them usable names.
INACCESSIBLE = "\u271d"
HYP_NAME_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'.%s]*" % re.escape(INACCESSIBLE))

#: The prelude every probe is compiled under. ``autoImplicit false`` is not
#: decoration: with it on, a statement whose context is incomplete still
#: elaborates, with Lean binding the free names itself, so the compiler answers
#: about a theorem nobody wrote. Off, it fails to elaborate and the row is
#: counted instead of silently replaced.
DEFAULT_PRELUDE = "import Mathlib\nset_option autoImplicit false\n"


def bare_statement(statement):
    """The declaration alone, with any ``import`` lines taken off the front.

    A statement from the corpora carries its own prelude; in a batched file the
    prelude is written once at the top and each case contributes one
    declaration, so the imports have to come off here.
    """
    lines = [ln for ln in statement.splitlines()
             if ln.strip() and not ln.strip().startswith("import ")]
    return "\n".join(lines).strip()


def build_file(cases, prelude=DEFAULT_PRELUDE):
    """One Lean file holding every case, and the line span of each.

    A case is ``{"tag", "statement", "path", "step", "ns", "ctx"}``: the
    statement to prove, the tactics already applied, the one step under test,
    the namespaces the declaration was written in, and the ``variable`` lines
    that were in force where it stood. The span is returned so a diagnostic can
    be mapped back to the case that caused it.
    """
    lines = prelude.rstrip().splitlines()
    lines.extend(STEP_MACRO.strip().splitlines())
    lines.append("")
    spans = {}
    macro_end = len(lines)
    for case in cases:
        decl = rename(bare_statement(case["statement"]),
                      "probe_" + case["tag"])
        decl_lines = decl.splitlines()
        decl_lines[-1] += " := by"
        namespaces = list(case.get("ns") or ())
        start = len(lines) + 1
        # A declaration lifted from a file may take its types from the
        # ``variable`` block of the section it stood in, and a statement whose
        # free names are left to the elaborator is not the statement that was
        # cut out: ``autoImplicit`` binds them to whatever it likes.
        #
        # The context goes inside a section of the case's own. ``universe u``
        # and ``variable`` are scoped by a section and not by anything else, so
        # writing them at the top level once per case made the second case in a
        # frontier fail with "a universe level named u has already been
        # declared" - a batched case that closes on its own read as a failed
        # step, and the search was charged for the harness's file.
        lines.append("section")
        lines.extend(case.get("ctx") or ())
        lines.extend("namespace %s" % name for name in namespaces)
        lines.extend(decl_lines)
        for step in case.get("path") or []:
            lines.extend("  " + part for part in step.splitlines())
        # The step is emitted as a tactic and the log follows it, rather than
        # being handed to the macro as an argument. A step is often several
        # lines - ``constructor`` and the bullets under it, an ``induction`` and
        # its cases - and as a macro argument only its first line was indented,
        # so the bullets arrived at column zero and Lean called them an
        # unexpected token instead of a tactic.
        for part in (case.get("step") or "skip").splitlines():
            lines.append("  " + part)
        lines.append('  STEPLOG "%s" [skip]' % case["tag"])
        # A statement lifted from a Mathlib file only elaborates inside the
        # namespaces it was written in, and each case opens its own so one
        # case's names cannot leak into the next one's ``simp``.
        lines.extend("end %s" % name for name in reversed(namespaces))
        lines.append("end")
        spans[case["tag"]] = (start, len(lines))
    return "\n".join(lines) + "\n", spans, macro_end


def parse(raw, spans, macro_end):
    """States, closures and errors, attributed to the case that produced them.

    An error that lands outside every case's span is reported as stray and
    blamed on nobody. Handing it to the first case without one looks tidy and
    is actively wrong: the blamed case is dropped for having an error while it
    still holds the goals the search needs, and the case that really failed
    reads clean. A search built on that learns to trust a failed step.
    """
    out = {tag: {"goals": [], "closed": False, "error": None}
           for tag in spans}
    stray = []
    buf, buf_tag = None, None
    for line in raw.splitlines():
        closed = CLOSED_RE.search(line)
        if closed and closed.group("tag") in out:
            out[closed.group("tag")]["closed"] = True
            continue
        opened = OPEN_RE.search(line)
        if opened:
            buf_tag = opened.group("tag")
            buf = [opened.group("body")] if buf_tag in out else None
        elif buf is not None:
            buf.append(line)
        if buf is not None and END in (buf[-1] if buf else ""):
            text = "\n".join(buf)
            text = text[:text.rindex(END)]
            out[buf_tag]["goals"].append(text.strip("\n"))
            buf, buf_tag = None, None
            continue
        err = ERROR_RE.match(line)
        if err:
            start = int(err.group("line"))
            if err.group("msg").strip() == OPEN_GOALS:
                continue
            for tag, (lo, hi) in spans.items():
                if lo <= start <= hi and out[tag]["error"] is None:
                    out[tag]["error"] = err.group("msg")
                    break
            else:
                if start > macro_end:
                    stray.append(err.group("msg"))
    return out, stray


def run_steps(cases, project=None, timeout=300, prelude=DEFAULT_PRELUDE):
    """Apply each case's step and return the goals that remain.

    One compile for the whole list: that is the point, since the import is the
    expensive part and a search expands a frontier at a time.
    """
    if not cases:
        return {"cases": [], "seconds": 0.0, "errors": []}
    src, spans, macro_end = build_file(cases, prelude)
    res = leancheck.compile_lean(
        src, project=project if project is not None
        else leancheck.default_project(), timeout=timeout)
    parsed, stray = parse(res["raw"], spans, macro_end)
    rows = []
    for case in cases:
        row = dict(parsed[case["tag"]])
        row["tag"] = case["tag"]
        row["step"] = case["step"]
        if row["closed"] and (row["goals"] or row["error"]):
            # A closure marker beside a diagnostic is the branch-template case:
            # the branch reported its open goals as errors, which emptied the
            # tactic state. Nothing was proved, so read it as open.
            row["note"] = "closure marker contradicted by goals or errors"
            row["closed"] = False
        rows.append(row)
    return {"cases": rows, "seconds": round(res["seconds"], 1),
            "errors": res["errors"][:3], "stray": stray[:5],
            "raw_head": res["raw"][:400]}


TAG_RE = re.compile(r"^\s*case (?P<tag>[A-Za-z0-9_.']+)\s*$", re.M)


def target_of(state):
    """The part after the turnstile: what has to be proved."""
    for i, line in enumerate(state.splitlines()):
        if "\u22a2" in line:
            return "\n".join([line.split("\u22a2", 1)[1]]
                             + state.splitlines()[i + 1:]).strip()
    return state.strip()


def hyps_of(state):
    """The local context as ``(name, type)`` pairs.

    A hypothesis is what a step can use without retrieval: ``rw [ih]`` needs
    nothing from an index. Lines up to the turnstile, minus the case label.
    Inaccessible names are reported as they are, since a caller needs to know
    they exist even though it cannot write them.
    """
    out = []
    for line in state.splitlines():
        if "\u22a2" in line:
            break
        if TAG_RE.match(line) or not line.strip():
            continue
        name, sep, rest = line.partition(" : ")
        if sep and HYP_NAME_RE.fullmatch(name.strip()):
            out.append((name.strip(), rest.strip()))
    return out


def readable_hyps(state):
    """The hypotheses a tactic may name: everything but the dagger ones."""
    return [(n, t) for n, t in hyps_of(state) if INACCESSIBLE not in n]


def inaccessible_hyps(state):
    """The hypotheses Lean named itself, which only ``rename_i`` can address."""
    return [n for n, _ in hyps_of(state) if INACCESSIBLE in n]


def case_tag(state):
    m = TAG_RE.search(state)
    return m.group("tag") if m else None


ODD_NUMBERS = ("theorem claim (n : Nat) : "
               "Finset.sum (Finset.range n) (fun k => 2 * k + 1) = n ^ 2")


def main():
    """The gate: does the compiler hand back the induction subgoals?"""
    root = run_steps([{"tag": "c0", "statement": ODD_NUMBERS, "path": [],
                       "step": "skip"}])
    print("root %.1fs closed=%s goals=%d" % (
        root["seconds"], root["cases"][0]["closed"],
        len(root["cases"][0]["goals"])))
    for i, goal in enumerate(root["cases"][0]["goals"]):
        print("  goal %d tag=%s hyps=%s" % (i, case_tag(goal),
                                            [h[0] for h in hyps_of(goal)]))
    if root["cases"][0]["error"]:
        print("  ERROR", root["cases"][0]["error"])
        return 1
    children = run_steps([
        {"tag": "c1", "statement": ODD_NUMBERS, "path": [],
         "step": "induction n"},
    ])
    row = children["cases"][0]
    print("induction %.1fs closed=%s goals=%d err=%s" % (
        children["seconds"], row["closed"], len(row["goals"]), row["error"]))
    for i, goal in enumerate(row["goals"]):
        print("  child %d tag=%s target=%s" % (
            i, case_tag(goal), target_of(goal)[:60]))
    if not row["goals"]:
        return 1
    leaves = run_steps([
        {"tag": "z", "statement": ODD_NUMBERS, "path": ["induction n"],
         "step": "rotate_left 0; simp"},
        {"tag": "s", "statement": ODD_NUMBERS, "path": ["induction n"],
         "step": "rotate_left 1; simp"},
    ])
    for case in leaves["cases"]:
        print("leaf %s closed=%s goals=%d err=%s" % (
            case["tag"], case["closed"], len(case["goals"]),
            (case["error"] or "")[:70]))
    print("STEPRUN-DONE")
    return 0


if __name__ == "__main__":
    sys.exit(main())
