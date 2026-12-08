"""A tier of lemma-application statements: the residual C could not close.

The other corpora were built so a tactic ladder can reach them. This one is
built the other way: each statement is a single named lemma away from
closure, and no rung the ladder owns (rfl, decide, simp, omega, grind, ...)
applies directly. It is the smallest honest test of the hybrid - does
premise retrieval plus a rung template close what search alone cannot?

Every gold is verified with the oracle before it is used: an item whose
gold does not compile is dropped, not shipped (the codegen branch's
verify-or-drop rule).

Usage:
    python mathlemma.py [--verify] [--project PATH]
"""

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "prover"))
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))

PRELUDE = "import Mathlib\n"

ITEMS = [
    {"id": "lem_sin", "statement": "theorem lem_sin (x : ℝ) : "
     "HasDerivAt (fun y : ℝ => Real.sin y) (Real.cos x) x",
     "gold": "by exact Real.hasDerivAt_sin x", "lemma": "Real.hasDerivAt_sin",
     "title": "the derivative of sine at a point"},
    {"id": "lem_cos", "statement": "theorem lem_cos (x : ℝ) : "
     "HasDerivAt (fun y : ℝ => Real.cos y) (-Real.sin x) x",
     "gold": "by exact Real.hasDerivAt_cos x", "lemma": "Real.hasDerivAt_cos",
     "title": "the derivative of cosine at a point"},
    {"id": "lem_exp", "statement": "theorem lem_exp (x : ℝ) : "
     "HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x",
     "gold": "by exact Real.hasDerivAt_exp x", "lemma": "Real.hasDerivAt_exp",
     "title": "the derivative of the exponential"},
    {"id": "lem_sqrt", "statement": "theorem lem_sqrt (x : ℝ) : "
     "Real.sqrt (x ^ 2) = |x|",
     "gold": "by exact Real.sqrt_sq_eq_abs x",
     "lemma": "Real.sqrt_sq_eq_abs",
     "title": "the square root of a square"},
    {"id": "lem_prime", "statement": "theorem lem_prime : Nat.Prime 2",
     "gold": "by exact Nat.prime_two", "lemma": "Nat.prime_two",
     "title": "two is prime"},
    {"id": "lem_sq", "statement": "theorem lem_sq (x : ℝ) : 0 ≤ x ^ 2",
     "gold": "by exact sq_nonneg x", "lemma": "sq_nonneg",
     "title": "a square is non-negative"},
    {"id": "lem_pow", "statement": "theorem lem_pow : "
     "HasDerivAt (fun y : ℝ => y ^ 2) 6 3",
     "gold": "by\n  have h := hasDerivAt_pow 2 (3 : ℝ)\n"
             "  norm_num at h\n  simpa using h",
     "lemma": "hasDerivAt_pow", "title": "the derivative of x^2 at 3"},
    {"id": "lem_id", "statement": "theorem lem_id : "
     "HasDerivAt (fun y : ℝ => y) 1 3",
     "gold": "by exact hasDerivAt_id (3 : ℝ)",
     "lemma": "hasDerivAt_id", "title": "the derivative of the identity"},
]


def source(item, proof):
    return item.get("prelude", PRELUDE) + item["statement"] + " := " + proof + "\n"


def items(latex=False):
    out = []
    for item in ITEMS:
        row = dict(item)
        row.setdefault("prelude", PRELUDE)
        row["gold"] = item["gold"]
        if latex:
            row["latex"] = (r"\begin{verbatim}%s := %s\end{verbatim}"
                            % (item["statement"], item["gold"]))
        out.append(row)
    return out


def main():
    import argparse
    import leancheck

    ap = argparse.ArgumentParser()
    ap.add_argument("--verify", action="store_true")
    ap.add_argument("--project", default=leancheck.default_project())
    args = ap.parse_args()
    if not args.verify:
        for it in ITEMS:
            print("%-12s %s" % (it["id"], it["title"]))
        return 0

    ok = 0
    for it in ITEMS:
        r = leancheck.compile_lean(source(it, it["gold"]), project=args.project)
        ok += 1 if r["ok"] else 0
        print("%-12s %s %s" % (it["id"], "GOLD-OK" if r["ok"] else "GOLD-FAIL",
                               "" if r["ok"] else r["errors"][:1]), flush=True)
    print("MATHLEMMA-VERIFY %d/%d" % (ok, len(ITEMS)))
    return 0 if ok == len(ITEMS) else 1


if __name__ == "__main__":
    sys.exit(main())
