"""Turning a spoken question into the statement it is about.

A session answers the question people ask, so the words they typed have to
become a Lean statement somewhere. This suite holds that reading to the three
rules that keep it honest:

  1. the reading is a rename over a catalogue, so every word either becomes a
     symbol or is refused by name, and no word is ever dropped;
  2. the reading says how sure it is, and an unsure one names the word that
     makes it unsure;
  3. a calculus reading carries the proof the catalogue knows is standard, so
     claiming the answer is a compile and not a guess.

A wrong reading that compiles is worse than a refusal, which is why the
refusal gates matter as much as the acceptance ones. The rear gates cross
check the catalogue against the two other suites: the statements it produces
have to be the shape the ladder and the encoder already expect.

No toolchain is needed here. Whether the statements compile is the server
suite's job, so this file runs on a bare machine.

Run: python3 prover/phrase_test.py
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import phrase  # noqa: E402

FAILS = []
TOTAL = [0]


def gate(name, ok, detail=""):
    print("%s %s %s" % ("PASS" if ok else "FAIL", name, detail))
    TOTAL[0] += 1
    if not ok:
        FAILS.append(name)


def only(question):
    """The best reading of a question, or the reading and why there is none."""
    readings, unknown = phrase.read(question)
    if not readings:
        return None, unknown
    return readings[0], unknown


def main():
    # -- words become symbols ------------------------------------------------
    one, unknown = only("is n times 1 still n?")
    gate("multiplication reads as *",
         one is not None and "n * 1 = n" in one["statement"], one and one["statement"])
    gate("a question mark is not a word", unknown == [], unknown)

    two, _ = only("does n plus zero equal n")
    gate("addition reads as + and the type as Nat",
         two is not None and two["statement"] == "theorem claim (n : Nat) : n + 0 = n",
         two and two["statement"])

    square, _ = only("is it true that n squared equals n times n")
    gate("squared reads as an exponent",
         square is not None and "n ^ 2 = n * n" in square["statement"],
         square and square["statement"])

    order, _ = only("3 is less than 5")
    gate("a comparison keeps its relation",
         order is not None and order["statement"] == "theorem claim : (3 : Nat) < 5",
         order and order["statement"])

    # -- binders and types ---------------------------------------------------
    gate("a binder names each variable once",
         one is not None and "(n : Nat)" in one["statement"]
         and "(n n" not in one["statement"], one and one["statement"])

    letters, _ = only("prove that a plus b equals b plus a")
    gate("the article a is a variable, not an article",
         letters is not None
         and letters["statement"] == "theorem claim (a b : Nat) : a + b = b + a",
         letters and letters["statement"])

    minus, _ = only("n minus 1 plus 1 is n")
    gate("subtraction types as Int",
         minus is not None and "(n : Int)" in minus["statement"],
         minus and minus["statement"])

    listing, _ = only("the empty list appended to l gives l")
    gate("an append types as List Nat",
         listing is not None and "(l : List Nat)" in listing["statement"]
         and "[] ++ l = l" in listing["statement"], listing and listing["statement"])

    logic, _ = only("p and q implies q and p")
    gate("connectives type as Prop",
         logic is not None and "(p q : Prop)" in logic["statement"]
         and "\u2192" in logic["statement"], logic and logic["statement"])

    # -- confidence ----------------------------------------------------------
    gate("a copula is a medium reading",
         one is not None and one["confidence"] == "medium", one and one["confidence"])
    gate("and it says which word it leaned on",
         one is not None and "copula" in one["note"], one and one["note"])
    gate("an explicit relation is a high reading",
         two is not None and two["confidence"] == "high", two and two["confidence"])

    # -- refusals ------------------------------------------------------------
    none, unknown = only("what is the colour of the sky")
    gate("an unknown word is refused", none is None and len(unknown) == 2, unknown)
    gate("the refusal names the words",
         "colour" in unknown and "sky" in unknown, unknown)

    relationless, unknown = only("n times 1")
    gate("a claim with no relation is refused",
         relationless is None and unknown == [], (relationless, unknown))

    # -- what the display says ----------------------------------------------
    gate("the formula is the claim, not the Lean ascription",
         order is not None and order["latex"] == "$3 < 5$", order and order["latex"])
    gate("the type is shown as a reader writes it",
         two is not None and two["over"] == "\\mathbb{N}", two and two["over"])

    # -- calculus ------------------------------------------------------------
    deriv, _ = only("the derivative of x squared at 3")
    gate("the power rule gives the value",
         deriv is not None and "(6 : \u211d)" in deriv["statement"],
         deriv and deriv["statement"])
    gate("x itself is its own case",
         only("the derivative of x at 3")[0]["statement"].endswith("(3 : \u211d)")
         and "=> x)" in only("the derivative of x at 3")[0]["statement"],
         only("the derivative of x at 3")[0]["statement"])
    gate("a limit is the value it tends to",
         only("limit of x squared as x tends to 3")[0]["statement"].endswith(
             "(nhds (9 : \u211d))"),
         only("limit of x squared as x tends to 3")[0]["statement"])
    gate("a calculus reading carries its proof",
         deriv is not None and len(deriv["hints"]) == 1
         and "hasDerivAt_pow" in deriv["hints"][0], deriv and len(deriv["hints"]))
    gate("a calculus reading asks for Mathlib",
         deriv is not None and deriv["prelude"].startswith("import Mathlib"),
         deriv and deriv["prelude"])
    gate("a calculus sentence is not balanced as arithmetic",
         len(phrase.read("the derivative of x squared at 3")[0]) == 1,
         phrase.read("the derivative of x squared at 3")[0])

    # -- what the server expects --------------------------------------------
    verbatim, _ = only("theorem t (n : Nat) : n + 0 = n")
    gate("a Lean statement is passed through unread",
         verbatim is not None and verbatim["statement"] == "theorem t (n : Nat) : n + 0 = n",
         verbatim and verbatim["statement"])

    pasted, _ = only("theorem t (n : Nat) : n + 0 = n := rfl")
    gate("a pasted proof is dropped, because the model writes that part",
         pasted is not None and ":=" not in pasted["statement"],
         pasted and pasted["statement"])

    shapes = []
    for question in ("is n times 1 still n?", "3 is less than 5",
                     "p and q implies q and p", "the derivative of x at 3"):
        reading = only(question)[0]
        shapes.append(reading is not None
                      and reading["statement"].startswith("theorem "))
    gate("every reading is a theorem the ladder can take", all(shapes), shapes)

    # -- the shapes whose proof is carried, not searched for -----------------
    odd, _ = only("the sum of the first n odd numbers is n squared")
    gate("an odd sum reads as a Finset sum",
         odd is not None and "Finset.sum (Finset.range n)" in odd["statement"]
         and "2 * k + 1" in odd["statement"], odd and odd["statement"])
    gate("an odd sum carries the induction it needs",
         odd is not None and any("induction n with" in hint
                                 for hint in odd["hints"]),
         odd and odd["hints"])
    gate("an odd sum is one reading, not an arithmetic guess",
         odd is not None and odd["type"] == "Nat" and odd["prelude"].strip()
         == "import Mathlib", odd and odd["type"])

    adding, _ = only("adding up the first n odd numbers gives n squared")
    gate("the adding-up phrasing reads the same statement",
         adding is not None and odd is not None
         and adding["statement"] == odd["statement"],
         adding and adding["statement"])

    even, unknown = only("the sum of the first n even numbers is n squared")
    gate("a sum it cannot read is refused and says why",
         even is None and "sum" in unknown and "even" in unknown, unknown)

    named = [word for word in phrase.FAMILY_WORDS
             if not isinstance(phrase.FAMILY_WORDS[word], str)
             or "`" not in phrase.FAMILY_WORDS[word]]
    gate("every family word names the shape it reads", named == [], named)

    total = TOTAL[0]
    print("PHRASE-DONE %d/%d" % (total - len(FAILS), total))
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
