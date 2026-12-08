"""Gates for the state corpus: the context, the split, and what counts as a pair.

Everything here is pure. The replay itself is checked by running the module
against Mathlib, which is a measurement rather than a gate.
"""

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import proofsteps  # noqa: E402

TOTAL = [0]


def gate(name, ok, detail=""):
    TOTAL[0] += 1
    print("%s %s%s" % ("PASS" if ok else "FAIL", name,
                       ("" if ok else "  <- " + str(detail)) if detail else ""))
    return ok


def main():
    total = 0

    text = """namespace Foo
variable {G : Type*} [Group G]
section Inner
variable (x y : G)
theorem t (n : Nat) : n + 0 = n := by
  simp
end Inner
theorem u : True := by
  trivial
end Foo
""".split("\n")
    at = proofsteps.frames(text)

    gate("a namespace is in force for the lines under it",
         "Foo" in at[4][0], at[4][0])
    gate("a variable block reaches a declaration inside its section",
         any("variable (x y : G)" in c for c in at[4][1]), at[4][1])
    gate("the outer variable block is carried too",
         any("[Group G]" in c for c in at[4][1]), at[4][1])
    gate("end closes the section's context",
         not any("variable (x y : G)" in c for c in at[7][1]), at[7][1])
    gate("a line before any variable block inherits none",
         at[0][1] == (), at[0][1])

    gate("an inline proof is one step",
         proofsteps.split_steps("by simp\n") == ["simp"],
         proofsteps.split_steps("by simp\n"))
    gate("a bulleted case stays one step",
         proofsteps.split_steps("by\n  induction n with\n  | zero => simp\n"
                                "  | succ k ih => simp\n")
         == ["induction n with\n| zero => simp\n| succ k ih => simp"],
         proofsteps.split_steps("by\n  induction n with\n  | zero => simp\n"
                                "  | succ k ih => simp\n"))
    gate("a continuation line stays with its step",
         proofsteps.split_steps("by\n  rw [a,\n    b]\n  ring\n")
         == ["rw [a,\n  b]", "ring"],
         proofsteps.split_steps("by\n  rw [a,\n    b]\n  ring\n"))
    gate("a dedent ends the proof",
         proofsteps.split_steps("by\n  simp\ntheorem next : True := by\n"
                                "  trivial\n") == ["simp"],
         proofsteps.split_steps("by\n  simp\ntheorem next : True := by\n"
                                "  trivial\n"))
    gate("a term-mode proof has no steps",
         proofsteps.split_steps("rfl\n") == [])

    decl = {"name": "t", "sig": "theorem t (n : Nat) : n + 0 = n",
            "ns": ["Foo"], "ctx": ["variable (n : Nat)"],
            "steps": ["simp", "ring"], "file": "F.lean"}
    cases = proofsteps.cases_for(decl)
    gate("one probe per step boundary", len(cases) == 2, len(cases))
    gate("the first probe logs the state before any step",
         cases[0]["path"] == [] and cases[0]["step"] == "skip", cases[0])
    gate("the second probe replays only what precedes it",
         cases[1]["path"] == ["simp"], cases[1])
    gate("a probe carries the declaration's context",
         decl["ctx"] == ["variable (n : Nat)"])

    result = {"cases": [
        {"tag": "p0", "error": None, "closed": False, "goals": ["|- n + 0 = n"]},
        {"tag": "p1", "error": None, "closed": True, "goals": []},
    ]}
    rows = proofsteps.pairs_from(decl, result)
    gate("a pair is the state and the step that follows it",
         len(rows) == 1 and rows[0]["step"] == "simp"
         and rows[0]["next"] == "ring" and rows[0]["state"] == "|- n + 0 = n",
         rows)

    stopped = {"cases": [
        {"tag": "p0", "error": "unknown identifier", "closed": False,
         "goals": []},
    ]}
    gate("a boundary that errored contributes nothing",
         proofsteps.pairs_from(decl, stopped) == [])

    closed_early = {"cases": [
        {"tag": "p0", "error": None, "closed": True, "goals": []},
    ]}
    gate("a boundary that closed leaves nothing to predict",
         proofsteps.pairs_from(decl, closed_early) == [])

    empty = {"cases": [
        {"tag": "p0", "error": None, "closed": False, "goals": []},
    ]}
    gate("a boundary with no goals reported contributes nothing",
         proofsteps.pairs_from(decl, empty) == [])

    row = {"state": "|- n + 0 =\n  n", "step": "simp"}
    doc = proofsteps.document(row)
    gate("a document is one state and one step on two lines",
         doc.startswith("STATE ") and doc.rstrip().endswith("STEP simp")
         and doc.count("\n") == 2, repr(doc))
    gate("a multi-line state is flattened into one prompt line",
         "n + 0 = n" in doc.split("\n")[0], repr(doc))

    print("\nPROOFSTEPS-TEST-DONE %d/%d" % (TOTAL[0], TOTAL[0]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
