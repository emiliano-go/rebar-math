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
    source, marks = proofsteps.probe_source(decl)
    gate("one declaration holds every state of a proof",
         source.count("theorem probe_state") == 1,
         source.count("theorem probe_state"))
    gate("a state is logged before the first step and after each one",
         len(marks) == 3 and 'STEPLOG "s0"' in source
         and 'STEPLOG "s2"' in source, marks)
    gate("a probe carries the declaration's context",
         "variable (n : Nat)" in source and "namespace Foo" in source,
         source.split("\n")[:8])
    gate("a mark points at the log call it belongs to",
         source.split("\n")[marks[0] - 1].strip().startswith('STEPLOG "s0"'),
         source.split("\n")[marks[0] - 1])

    states = [{"goals": ["|- n + 0 = n"], "closed": False, "error": None},
              {"goals": ["|- n = n"], "closed": False, "error": None},
              {"goals": [], "closed": True, "error": None}]
    rows = proofsteps.pairs_from(decl, states)
    gate("a pair is a state and the step it is waiting for",
         len(rows) == 2 and rows[0]["step"] == "simp"
         and rows[1]["step"] == "ring"
         and rows[0]["state"] == "|- n + 0 = n", rows)
    gate("a state that closed leaves nothing to predict",
         proofsteps.pairs_from(decl, [{"goals": [], "closed": True,
                                       "error": None}]) == [])
    gate("an error contributes nothing at or after it",
         proofsteps.pairs_from(decl, [{"goals": ["|- x"], "closed": False,
                                       "error": "unknown identifier"}]) == [])
    gate("a state with no goals reported contributes nothing",
         proofsteps.pairs_from(decl, [{"goals": [], "closed": False,
                                       "error": None}]) == [])

    raw = ('STATELOG "s0" |- n + 0 = n ENDSTATELOG\n'
           'STATELOG "s1" |- n = n ENDSTATELOG\n'
           'F.lean:12:4: error: unknown tactic\n')
    got = proofsteps.probe_states(raw, [7, 9, 12])
    gate("a state before an error survives it",
         len(got) == 3 and got[0]["goals"] == ["|- n + 0 = n"]
         and got[1]["goals"] == ["|- n = n"], got)
    gate("the state an error reaches is dropped with its message",
         got[2]["error"] == "unknown tactic", got[2])
    gate("an error below the last log leaves every state intact",
         proofsteps.probe_states(
             'STATELOG "s0" |- a ENDSTATELOG\nF.lean:40:1: error: bad end\n',
             [3])[0]["goals"] == ["|- a"])
    gate("unsolved goals is not an error",
         proofsteps.probe_states(
             "F.lean:5:2: error: unsolved goals\n"
             'STATELOG "s0" |- a ENDSTATELOG\n', [6])[0]["goals"] == ["|- a"])
    gate("a goal that spans lines is kept whole",
         proofsteps.probe_states(
             'STATELOG "s0" |- f\n  x ENDSTATELOG\n', [9])[0]["goals"]
         == ["|- f\n  x"])

    row = {"state": "|- n + 0 =\n  n", "step": "simp"}
    doc = proofsteps.document(row)
    gate("a document is one state and one step on two lines",
         doc.startswith("STATE ") and doc.rstrip().endswith("STEP simp")
         and doc.count("\n") == 2, repr(doc))
    gate("a multi-line state is flattened into one prompt line",
         "n + 0 = n" in doc.split("\n")[0], repr(doc))

    # The context a declaration is lifted with decides what its statement means.
    block = ["instance : Foo where", "  field := x"]
    gate("a block instance is not lifted",
         proofsteps.complete(block[0].strip(),
                            proofsteps.deeper(block, 0)) is False)
    gate("a command that continues on the next line is not lifted",
         proofsteps.complete("instance : Foo :=", True) is False)
    gate("a single-line instance is lifted",
         proofsteps.complete("@[simp] instance : Foo := bar", False) is True)
    gate("a declaration is not mistaken for a block",
         proofsteps.deeper(["variable (n : Nat)", "theorem t : True"], 0)
         is False)
    gate("an instance is renamed so it cannot collide",
         proofsteps.rename_instances(["instance foo : Bar := x"])[0]
         == "instance probeInst0 : Bar := x")
    gate("an anonymous instance is renamed too",
         proofsteps.rename_instances(["instance : Bar := x"])[0]
         == "instance probeInst0 : Bar := x")
    gate("the prelude stops Lean inventing the names",
         "autoImplicit false" in proofsteps.steprun.DEFAULT_PRELUDE)

    print("\nPROOFSTEPS-TEST-DONE %d/%d" % (TOTAL[0], TOTAL[0]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
