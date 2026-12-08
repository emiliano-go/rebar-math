"""The step executor's own arithmetic, held to what it claims.

The search is only as honest as the reading under it: a log is attributed to
the wrong case, an error is blamed on the wrong step, or a goal state is
truncated - and the run reports a closure that never happened. That is not a
hypothetical, it is what the first version of this module did: an error raised
by one case was handed to the first case that had none, so the step that worked
was dropped for having failed and a step that failed looked clean.

So the gates below are about building, parsing and candidate selection. Whether
a step closes a goal is a compile and belongs to the run, not here; keeping it
out is what lets this suite run on a bare machine.

Run: python3 prover/stepsearch_test.py
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import steprun as sr  # noqa: E402
import stepsearch as ss  # noqa: E402

FAILS = []
TOTAL = [0]


def gate(name, ok, detail=""):
    print("%s %s %s" % ("PASS" if ok else "FAIL", name, detail))
    TOTAL[0] += 1
    if not ok:
        FAILS.append(name)


#: A succ goal whose hypotheses Lean named itself, which is the case that made
#: ``rename_i`` necessary: the dagger names cannot be written in a tactic. The
#: case label sits on its own line, as ppGoal prints it - gluing it to the
#: first hypothesis makes the parser read a name that contains a space.
STATE_SUCC = (
    "case succ\n"
    "n\u271d : \u2115\n"
    "a\u271d : \u2211 k \u2208 Finset.range n\u271d, (2 * k + 1) = n\u271d ^ 2\n"
    "\u22a2 \u2211 k \u2208 Finset.range (n\u271d + 1), (2 * k + 1) = (n\u271d + 1) ^ 2")

#: The same goal once ``rename_i h0 h1`` has given the hypotheses names.
STATE_NAMED = (
    "case succ\n"
    "h0 : \u2115\n"
    "h1 : \u2211 k \u2208 Finset.range h0, (2 * k + 1) = h0 ^ 2\n"
    "\u22a2 \u2211 k \u2208 Finset.range (h0 + 1), (2 * k + 1) = (h0 + 1) ^ 2")

STATEMENT = ("import Mathlib\n"
             "theorem claim (n : Nat) : "
             "Finset.sum (Finset.range n) (fun k => 2 * k + 1) = n ^ 2")

#: A statement that cannot elaborate without the section it was written in,
#: which is the whole point of carrying the context along with it.
CTX_LINE = "variable {\u03b1 : Type} [AddCommMonoid \u03b1]"
CTX_STATEMENT = "theorem claim (a : \u03b1) : a + 0 = a"


def main():
    gate("a statement loses its prelude",
         sr.bare_statement(STATEMENT).startswith("theorem claim"))
    gate("the prelude is not left in the middle",
         "import Mathlib" not in sr.bare_statement(STATEMENT))

    cases = [{"tag": "a", "statement": STATEMENT, "path": [], "step": "skip"},
             {"tag": "b", "statement": STATEMENT,
              "path": ["induction n"], "step": "skip"}]
    src, spans, macro_end = sr.build_file(cases)
    lines = src.splitlines()
    gate("a span opens on the case's own section",
         lines[spans["a"][0] - 1].strip() == "section")
    gate("a span holds its own declaration",
         any("theorem probe_b" in lines[i - 1]
             for i in range(spans["b"][0], spans["b"][1] + 1)))
    gate("a span covers its own log and closes the section",
         any("STEPLOG" in lines[i - 1]
             for i in range(spans["b"][0], spans["b"][1] + 1))
         and lines[spans["b"][1] - 1].strip() == "end")
    gate("the header ends before the first case", macro_end < spans["a"][0])

    with_ctx = [{"tag": "c", "statement": CTX_STATEMENT, "path": [],
                 "step": "skip", "ctx": [CTX_LINE]}]
    src_ctx, spans_ctx, _ = sr.build_file(with_ctx)
    ctx_lines = src_ctx.splitlines()
    lo, hi = spans_ctx["c"]
    gate("a case carries the context it was written in",
         any(CTX_LINE in ctx_lines[i - 1] for i in range(lo, hi + 1)))
    body = "\n".join(ctx_lines[lo - 1:hi])
    gate("the context sits inside a section, not at the top level",
         body.index("section") < body.index("variable")
         < body.index("theorem"))
    gate("one section per case, so a universe cannot be declared twice",
         src.count("\nsection\n") == len(cases)
         and src.count("\nend\n") == len(cases))

    raw = ('STATELOG "a" n : \u2115\n'
           '\u22a2 n + 0 = n ENDSTATELOG\n'
           'CLOSEDLOG "b"\n'
           '/tmp/x.lean:9:3: error: bad thing\n'
           '/tmp/x.lean:12:3: error(lean.unknownIdentifier): Unknown identifier `q`\n'
           '/tmp/x.lean:20:3: error: unsolved goals\n'
           '/tmp/x.lean:30:1: error: stray one\n')
    parsed, stray = sr.parse(raw, {"a": (9, 10), "b": (12, 13)}, 5)
    gate("a log is attributed by tag, quotes and all",
         len(parsed["a"]["goals"]) == 1)
    gate("a multi-line state is gathered whole",
         "n + 0 = n" in parsed["a"]["goals"][0])
    gate("a closure is attributed to its own case", parsed["b"]["closed"])
    gate("an error inside a span lands on that case",
         parsed["a"]["error"] == "bad thing")
    gate("the error-with-code shape is an error too",
         parsed["b"]["error"] is not None
         and "unknownIdentifier" not in (parsed["b"]["error"] or ""))
    gate("unsolved goals is not an error",
         all("unsolved" not in (row["error"] or "") for row in parsed.values()))
    gate("an error outside every span is stray, not blamed",
         stray == ["stray one"])

    gate("the target is what follows the turnstile",
         sr.target_of(STATE_NAMED).startswith("\u2211 k \u2208 Finset.range (h0 + 1)"))
    gate("dagger hypotheses are reported, not hidden",
         [n for n, _ in sr.hyps_of(STATE_SUCC)] == ["n\u271d", "a\u271d"])
    gate("only the readable ones are offered as names",
         sr.readable_hyps(STATE_SUCC) == []
         and [n for n, _ in sr.readable_hyps(STATE_NAMED)] == ["h0", "h1"])

    succ_steps = ss.candidates(STATE_SUCC)
    gate("a rename is offered when Lean named the hypotheses",
         any(s.startswith("rename_i ") for s in succ_steps))
    gate("the rename names every dagger hypothesis",
         sum(1 for s in succ_steps if s.startswith("rename_i h0 h1")) == 1)
    gate("no rename is offered when nothing is inaccessible",
         not any(s.startswith("rename_i") for s in ss.candidates(STATE_NAMED)))

    named = ss.candidates(STATE_NAMED, names=["Finset.sum_range_succ"])
    gate("a supplied name is paired with a hypothesis",
         "rw [Finset.sum_range_succ, h1]" in named)
    gate("that pair is also offered with a closer",
         "rw [Finset.sum_range_succ, h1]; ring" in named)
    gate("induction is offered for the variable under the sum",
         "induction h0" in named)
    gate("candidates are unique",
         len(named) == len(set(named)))
    # The cap belongs to the search, not to the generator: a ranker is only
    # worth wiring if it chooses which candidates survive, and it cannot choose
    # among steps the generator already threw away. This gate pins the tail of
    # the list in place, which is exactly what an early cut used to remove.
    wide = ss.candidates(STATE_NAMED, names=["n1", "n2", "n3", "n4", "n5"])
    gate("the generator does not truncate what a ranker must choose from",
         len(wide) > ss.MAX_CANDIDATES and "exact n5" in wide,
         "%d candidates" % len(wide))

    gate("a focused goal needs no rotation",
         ss.path_of({"path": ("induction n",), "idx": 0}, "simp")
         == ["induction n", "simp"])
    gate("an unfocused goal is rotated into place first",
         ss.path_of({"path": ("induction n",), "idx": 1}, "simp")
         == ["induction n", "rotate_left 1", "simp"])
    gate("the slow rungs are out of the expansion loop",
         "grind" not in ss.fast_ladder() and "aesop" not in ss.fast_ladder())
    gate("the cheap rungs stay in it",
         "ring" in ss.fast_ladder() and "omega" in ss.fast_ladder())

    shapes = ["rw [h]"] * 60
    cut, _ = ss.shortlist(shapes, top=5)
    gate("the leaf policy survives the cut",
         any(step in ss.fast_ladder() for step in cut), cut[:8])
    gate("the ranked head still comes first",
         cut[:5] == shapes[:5] and len(cut) == 5 + len(ss.fast_ladder()),
         len(cut))
    head, scores = ss.shortlist(shapes, scores=list(range(60)), top=3)
    gate("a score rides with the step it belongs to",
         scores[:3] == [0, 1, 2] and len(scores) == len(head), scores[:6])

    print("STEPSEARCH-DONE %d/%d" % (TOTAL[0] - len(FAILS), TOTAL[0]))
    return 0 if not FAILS else 1


if __name__ == "__main__":
    raise SystemExit(main())
