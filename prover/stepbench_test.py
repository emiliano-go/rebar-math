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

import json
import tempfile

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
         prompt.startswith(b"STATE ") and flat[-30:].encode() in prompt
         and prompt.endswith(b"\nSTEP "),
         prompt[:40])
    gate("a state reaches the model on one line",
         b"\n" in prompt and prompt.count(b"\n") == 1)

    gate("a missing instance is a statement defect",
         sb.statement_level("failed to synthesize instance of type class"))
    gate("an unfinished proof is not a statement defect",
         not sb.statement_level("unsolved goals"))
    gate("an unknown name is a statement defect",
         sb.statement_level("unknown identifier `M`"))

    # "The residue" is everything the first rung leaves: the ones a later rung
    # got and the ones no rung got. That is the artifact's own definition, and
    # the reason it is not just "cost >= 2" matters - a declaration no rung
    # closes is the hardest stratum there is, not an absent one.
    gate("the residue is everything the first rung leaves",
         [r["name"] for r in sb.stratum(
             [row(name="a", ladder_cost=3), row(name="b", ladder_cost=1),
              row(name="c")], "residue")] == ["a", "c"])
    gate("the open stratum is the part no rung closed",
         [r["name"] for r in sb.stratum(
             [row(name="a", ladder_cost=3), row(name="c")], "open")] == ["c"])

    edit = {"cost": {"1": 3}, "no_elab_names": ["broken_one"]}
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "ladder.json")
        with open(path, "w", encoding="utf-8") as fh:
            json.dump(edit, fh)
        kept = sb.apply_ladder(path, [row(i=1, name="p", ladder_cost=1),
                                      row(i=2, name="broken_one"),
                                      row(i=3, name="q", ladder_cost=None)])
    gate("a declaration that never elaborated is dropped from the bench",
         [r["name"] for r in kept] == ["p", "q"])
    gate("the re-measured cost replaces the artifact's",
         kept[0]["ladder_cost"] == 3 and kept[0]["artifact_cost"] == 1
         and kept[1]["ladder_cost"] is None)

    # A probe that lets Lean bind the free names itself grades a different
    # theorem: the statement stays "fine" and the search is scored on a problem
    # nobody wrote.
    gate("the probe refuses to invent the variables a section would have bound",
         "set_option autoImplicit false" in sb.PRELUDE, sb.PRELUDE)

    print("STEPBENCH-DONE %d/%d" % (TOTAL[0] - len(FAILS), TOTAL[0]))
    return 0 if not FAILS else 1


if __name__ == "__main__":
    raise SystemExit(main())
