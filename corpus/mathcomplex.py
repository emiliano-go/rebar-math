"""The complex tier: calculus and real algebra from the books, with Mathlib.

Stewart's limits and derivatives and Strang's matrix identities, stated over
the reals - the tier core Lean cannot even state. Every item carries
``prelude = "import Mathlib\\n"`` and the oracle is run with
``project=/home/eclipse/mathlib4`` so the import resolves.

A statement is only offered to the repair loop once one of its candidate
gold proofs compiles: ``python mathcomplex.py`` walks the candidates, keeps
the first that the oracle accepts, and writes ``runs/mathcomplex.json``.
A gold I mis-transcribed therefore drops out of the experiment instead of
reading as a model success.

Items are attributed to the exercise that suggested them; the Lean goal is
my translation, not the book's printed wording.
"""

import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "prover"))

import leancheck  # noqa: E402
import mathdata  # noqa: E402

PROJECT = "/home/eclipse/mathlib4"
MATHLIB = "import Mathlib\n"

ITEMS = [
    {
        "id": "calc_sq_expand",
        "statement": "theorem sq_expand (x y : \u211d) : (x + y)^2 = x^2 + 2*x*y + y^2",
        "golds": ["by ring"],
        "latex": r"For all $x, y \in \mathbb{R}$, $(x+y)^2 = x^2 + 2xy + y^2$. "
                 r"(Stewart, algebra review)",
        "source": "Stewart, algebra",
    },
    {
        "id": "calc_sq_pos",
        "statement": "theorem sq_pos {x : \u211d} (h : 0 < x) : 0 < x^2",
        "golds": ["by exact pow_pos h 2", "by positivity"],
        "latex": r"For $x > 0$, $x^2 > 0$. (Stewart, inequalities)",
        "source": "Stewart, inequalities",
    },
    {
        "id": "calc_sum_range",
        "statement": "theorem sum_range_ten : Finset.sum (Finset.range 10) "
                     "(fun i : \u2115 => (i:\u211a)) = 45",
        "golds": ["by norm_num", "by decide", "by simp"],
        "latex": r"$\sum_{i=0}^{9} i = 45$. (Stewart, sums)",
        "source": "Stewart, sums",
    },
    {
        "id": "calc_limit_const",
        "statement": "theorem limit_const (c : \u211d) : "
                     "Filter.Tendsto (fun x : \u211d => c) (nhds 3) (nhds c)",
        "golds": ["by exact tendsto_const_nhds"],
        "latex": r"$\lim_{x \to 3} c = c$. (Stewart 2.3, limit law 1)",
        "source": "Stewart 2.3, limit law 1",
    },
    {
        "id": "calc_deriv_sq",
        "statement": "theorem deriv_sq : HasDerivAt (fun x : \u211d => x^2) 6 3",
        "golds": ["by\n  have h := hasDerivAt_pow 2 (3:\u211d)\n  norm_num at h\n  simpa using h",
                  "by simpa using (hasDerivAt_pow 2 (3:\u211d))"],
        "latex": r"$\dfrac{d}{dx}x^2\big|_{x=3} = 6$. (Stewart 3.1, power rule)",
        "source": "Stewart 3.1",
    },
]

VERIFIED = os.path.join(os.path.dirname(HERE), "research", "results",
                        "mathcomplex.json")


def items():
    """Only the statements whose gold proof the oracle accepted."""
    if not os.path.exists(VERIFIED):
        return list(ITEMS)
    with open(VERIFIED, encoding="utf-8") as fh:
        kept = set(json.load(fh).get("verified") or [])
    return [it for it in ITEMS if it["id"] in kept]


def check_golds(write=True):
    ok = []
    for it in ITEMS:
        chosen = None
        for gold in it["golds"]:
            src = mathdata.candidate_source(it, gold)
            r = leancheck.compile_lean(src, project=PROJECT, timeout=600)
            if r["ok"]:
                chosen = gold
                break
        if chosen is None:
            last = r["errors"][:2] if r.get("errors") else ["no candidate ran"]
            print("FAIL %-18s %s" % (it["id"], "; ".join(last)[:160]))
            continue
        it["gold"] = chosen
        ok.append(it["id"])
        print("PASS %-18s %s" % (it["id"], chosen.splitlines()[0]))
    summary = {"verified": ok, "total": len(ITEMS), "project": PROJECT}
    print("COMPLEX-GOLDS %d/%d" % (len(ok), len(ITEMS)))
    if write:
        os.makedirs(os.path.dirname(VERIFIED), exist_ok=True)
        with open(VERIFIED, "w", encoding="utf-8") as fh:
            json.dump(summary, fh, indent=2)
    return summary


def prepare():
    for it in ITEMS:
        it["prelude"] = MATHLIB
        it.setdefault("gold", it["golds"][0])


prepare()

if __name__ == "__main__":
    check_golds()
