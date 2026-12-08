"""Gates for the probe's two text operations: the rename and the strip.

Both are pure, and both have already caused a wrong measurement once. A copy
that kept its Mathlib name collided with the import and read as a failed step; a
copy that kept an attribute changed what the next probe's ``simp`` could see.
"""

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))

import steprun  # noqa: E402

TOTAL = [0]


def gate(name, ok, detail=""):
    TOTAL[0] += 1
    print("%s %s%s" % ("PASS" if ok else "FAIL", name,
                       ("" if ok else "  <- " + str(detail)) if detail else ""))
    return ok


def main():
    gate("a theorem is renamed",
         steprun.rename("theorem foo (n : Nat) : n = n", "probe_0")
         == "theorem probe_0 (n : Nat) : n = n",
         steprun.rename("theorem foo (n : Nat) : n = n", "probe_0"))
    gate("a lemma keeps its keyword and gains the new name",
         steprun.rename("lemma bar : True", "check_1") == "lemma check_1 : True",
         steprun.rename("lemma bar : True", "check_1"))
    gate("a modifier is kept and the name replaced",
         steprun.rename("protected theorem baz : True", "probe_2")
         == "protected theorem probe_2 : True",
         steprun.rename("protected theorem baz : True", "probe_2"))
    gate("a noncomputable modifier is kept",
         steprun.rename("noncomputable lemma qux (n : Nat) : n = n", "probe_3")
         == "noncomputable lemma probe_3 (n : Nat) : n = n",
         steprun.rename("noncomputable lemma qux (n : Nat) : n = n", "probe_3"))
    gate("an attribute is removed rather than carried",
         "@[simp]" not in steprun.rename("@[simp] theorem s : True", "probe_4"),
         steprun.rename("@[simp] theorem s : True", "probe_4"))
    gate("the name still changes under an attribute",
         steprun.rename("@[simp] theorem s : True", "probe_4")
         == "theorem probe_4 : True",
         steprun.rename("@[simp] theorem s : True", "probe_4"))
    gate("two attributes are both removed",
         steprun.rename("@[simp, norm_cast] lemma t : True", "probe_5")
         == "lemma probe_5 : True",
         steprun.rename("@[simp, norm_cast] lemma t : True", "probe_5"))
    gate("a statement that is already an application is left alone",
         steprun.rename("example : True", "probe_6") == "example : True",
         steprun.rename("example : True", "probe_6"))
    gate("the type of the declaration is untouched",
         "(n : Nat) : n + 0 = n" in steprun.rename(
             "theorem foo (n : Nat) : n + 0 = n", "probe_7"),
         steprun.rename("theorem foo (n : Nat) : n + 0 = n", "probe_7"))

    gate("an import line is taken off a statement",
         steprun.bare_statement("import Mathlib\ntheorem f : True")
         == "theorem f : True",
         steprun.bare_statement("import Mathlib\ntheorem f : True"))
    gate("a blank line is taken off too",
         steprun.bare_statement("\n\ntheorem f : True\n") == "theorem f : True",
         steprun.bare_statement("\n\ntheorem f : True\n"))

    print("\nSTEPRUN-TEST-DONE %d/%d" % (TOTAL[0], TOTAL[0]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
