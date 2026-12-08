"""The premise measurement's own arithmetic, held to what it claims.

The two stages of ``premiserank`` are a corpus of goals with their names and
three arms that differ only in that name list. Two things can go wrong and
both would flatter the numbers:

  1. a name that is a *hypothesis* is counted as a library lemma, so "retrieval
     found it" is reported for something retrieval was never asked for;
  2. the arms differ in more than the names - the tactic word, ``only``, or
     the ``using`` term drifts - and the comparison silently measures a
     different proof.

So the gates below are about classification and substitution, not about Lean.
Whether the swapped names close is a compile and belongs to the run, not to
this file; keeping it out is what lets this suite run on a bare machine.

Run: python3 prover/premiserank_test.py
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import premiserank as pr  # noqa: E402

FAILS = []
TOTAL = [0]


def gate(name, ok, detail=""):
    print("%s %s %s" % ("PASS" if ok else "FAIL", name, detail))
    TOTAL[0] += 1
    if not ok:
        FAILS.append(name)


#: A hypothesis in the binder list: ``simp [hS]``.
ITEM_HYP = {"gold": ["hS"], "sig": "theorem foo (hS : S = T) : a = b",
            "goal": "(hS : S = T) : a = b", "head": "by simp [hS]"}
#: A library lemma: nothing in the binders names it.
ITEM_LIB = {"gold": ["mul_sup"], "sig": "theorem bar (a b : α) : a ⊔ b = b ⊔ a",
            "goal": "(a b : α) : a ⊔ b = b ⊔ a",
            "head": "by simp [mul_sup]"}


def main():
    gate("a hypothesis is separated from a library lemma",
         pr.local_gold(ITEM_HYP) == ["hS"] and pr.local_gold(ITEM_LIB) == [])
    gate("a name with a unicode apostrophe is still a name",
         pr.local_gold({"gold": ["map_add'"], "sig": "theorem f (map_add' : P) : Q",
                        "goal": "Q"}) == ["map_add'"])
    gate("a gold name only a prefix of a binder is not a hypothesis",
         pr.local_gold({"gold": ["h"], "sig": "theorem f (hh : P) : Q",
                        "goal": "Q"}) == [])

    head = "by simp [mul_sup, add_comm]"
    gate("swapping keeps the tactic word",
         pr.with_names(head, ["a", "b"]).startswith("by simp "))
    gate("swapping replaces the whole list",
         pr.with_names(head, ["a", "b"]) == "by simp [a, b]")
    gate("swapping keeps only",
         pr.with_names("by simp only [x] at h", ["y"])
         == "by simp only [y] at h")
    gate("swapping keeps the using term",
         pr.with_names("by simpa [x] using hq", ["y"]) == "by simpa [y] using hq")
    gate("a tactic with no list gains one after the word",
         pr.with_names("by simp", ["y"]) == "by simp [y]")
    gate("swapping an empty list leaves no empty brackets",
         pr.with_names("by simp [x]", []) == "by simp")
    gate("the floor drops the names and the hypothesis",
         pr.bare("by simpa [x] using hq") == "by simp")
    gate("the floor keeps a non-simp tactic",
         pr.bare("by aesop (add simp [x])") == "by aesop")
    gate("a renamed declaration keeps its binders",
         pr.rename("theorem foo (a : α) : a = a", "rp_7")
         .startswith("theorem rp_7 (a : α)"))
    gate("a renamed lemma keeps the lemma keyword",
         pr.rename("lemma bar : P", "rp_0") == "lemma rp_0 : P")
    gate("suffix matching accepts a qualified name",
         pr.same("Nat.succ_eq_add_one", "succ_eq_add_one")
         and not pr.same("Nat.succ_eq_add_one", "succ_eq_add_two"))

    print("PREMISERANK-DONE %d/%d" % (TOTAL[0] - len(FAILS), TOTAL[0]))
    return 0 if not FAILS else 1


if __name__ == "__main__":
    raise SystemExit(main())
