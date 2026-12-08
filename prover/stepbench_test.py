"""What the bench is allowed to call a win.

The measurement this file gates has three ways to flatter itself, and all three
were live risks rather than hypotheticals:

    a closure the ladder already made in one call is not a saving, so closures
    and cost have to be counted apart rather than added up;

    a declaration whose statement does not even elaborate is an input defect,
    not a miss, and counting it as a failure hides a broken corpus behind a rate;

    a search that leaves no goals has found something worth checking, but the
    only proof is the one that compiles as a proof.

The strata, the attribute stripping and the summary arithmetic are all pure
Python, so they are gated here. The closures themselves are compiles and belong
to the run.

Run: /data/ornith-byte/venv/bin/python prover/stepbench_test.py
"""

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import stepbench as sb  # noqa: E402
import steprank as sk  # noqa: E402

FAILS = []
TOTAL = [0]


def gate(name, ok, detail=""):
    print("%s %s %s" % ("PASS" if ok else "FAIL", name, detail))
    TOTAL[0] += 1
    if not ok:
        FAILS.append(name)


def row(**kw):
    base = {"i": 1, "name": "d", "file": "F.lean", "ladder_cost": None,
            "closed": False, "compiles": 1, "verified": None,
            "reason": None, "steps": [], "depth": None, "cases": None,
            "seconds": 1.0}
    base.update(kw)
    return base


def main():
    residue = sb.load_items(sb.BENCH, "residue")
    wide = sb.load_items(sb.BENCH, "all")
    unclosed = sb.load_items(sb.BENCH, "open")

    gate("the residue is every stratum the first rung had to skip",
         residue and all((r.get("ladder_cost") or 99) >= 2 for r in residue),
         "%d rows" % len(residue))
    gate("the open stratum is what no rung closed at all",
         unclosed and all(not r.get("ladder_cost") for r in unclosed),
         "%d rows" % len(unclosed))
    gate("the whole bench holds every stratum",
         len(wide) > len(residue) >= len(unclosed))

    gate("an attribute is stripped off the statement",
         sb.statement_of({"sig": "@[simp] theorem a_b : x = x"})
         == "theorem a_b : x = x")
    gate("a modifier is stripped off the statement",
         sb.statement_of({"sig": "protected theorem a_b : x = x"})
         == "theorem a_b : x = x")
    gate("a lemma keeps the keyword it was written with",
         sb.statement_of({"sig": "lemma a_b : x = x"}) == "lemma a_b : x = x")

    new = sb.summarise([row(closed=True, verified=True)], "search", "residue", 1)
    gate("a closure the ladder could not reach is counted apart",
         new["closed_ladder_could_not"] == 1 and new["closed"] == 1)
    gate("a closure is only called verified when it compiled",
         new["verified"] == 1)
    gate("that closure keeps the steps that found it",
         new["newly_closed"] and new["newly_closed"][0]["steps"] == [])

    same = sb.summarise([row(closed=True, ladder_cost=1, compiles=1)],
                        "search", "residue", 1)
    gate("one call against the ladder's one call saves nothing",
         same["same_cost"] == 1 and same["cheaper_than_ladder"] == 0
         and same["closed_ladder_could_not"] == 0)

    cheap = sb.summarise([row(closed=True, ladder_cost=3, compiles=1)],
                         "search", "residue", 1)
    gate("a closure under the ladder's cost is counted cheaper",
         cheap["cheaper_than_ladder"] == 1 and cheap["costlier"] == 0)

    dear = sb.summarise([row(closed=True, ladder_cost=2, compiles=4)],
                        "search", "residue", 1)
    gate("a closure over the ladder's cost is counted dearer",
         dear["costlier"] == 1 and dear["cheaper_than_ladder"] == 0)

    bad = sb.summarise([row(reason="the statement does not elaborate")],
                       "search", "residue", 1)
    gate("a statement that does not elaborate is an input defect",
         bad["no_elab"] == 1 and bad["open_for_search"] == 0
         and bad["closed"] == 0)
    gate("the mean compiles divides by every declaration attempted",
         sb.summarise([row(compiles=1), row(compiles=5)], "search", "all",
                      1)["compiles_mean"] == 3.0)

    state = ("case succ\nn\u271d : \u2115\n"
             "long_hypothesis : \u2200 x, x = x\n"
             "\u22a2 \u2211 k \u2208 Finset.range (n\u271d + 1), "
             "(2 * k + 1) = (n\u271d + 1) ^ 2")
    prompt = sk.prompt_of(state, window=48)
    flat = " ".join(state.split())
    gate("the prompt is cut from the front, keeping the goal",
         prompt.startswith(b"GOAL ") and flat[-30:].encode() in prompt
         and prompt.endswith(b"\nSTEP "))
    gate("a state reaches the model on one line",
         b"\n" in prompt and prompt.count(b"\n") == 1)

    print("STEPBENCH-DONE %d/%d" % (TOTAL[0] - len(FAILS), TOTAL[0]))
    return 0 if not FAILS else 1


if __name__ == "__main__":
    raise SystemExit(main())
