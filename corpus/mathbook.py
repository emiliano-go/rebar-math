"""Book-sourced problems: exercises transcribed from the linear algebra and
calculus texts on this machine, as the branch's second corpus.

Two tiers, kept apart on purpose:

* ``LEAN_ITEMS`` - exercises whose claim is a concrete computation or a
  linear integer fact, encoded in core Lean 4 (no Mathlib) with a gold
  proof that this module verifies by compiling. Strang, *Introduction to
  Linear Algebra*, 5th ed.: Problem Sets 1.1 and 2.1; Determinants, the
  chapter 5 definition.
* ``LATEX_ITEMS`` - calculus exercises from Stewart, *Calculus*, 7th ed.
  (limits and derivatives). Their statements are typeset in LaTeX and
  their answers are text. Core Lean cannot state them - reals, limits and
  derivatives live in Mathlib - so the Lean encoding of the same exercises
  is in ``mathcomplex.py``, which runs the oracle inside the Mathlib
  project; these entries stay as the book-faithful wording.

Every item carries the exercise's provenance so the report can cite it.

Run: python mathbook.py    (compiles every gold proof)
"""

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "prover"))

import leancheck  # noqa: E402
import mathdata  # noqa: E402

LEAN_ITEMS = [
    # Strang 2.1, problem 1: the identity system has the solution
    # (x, y, z) = (2, 3, 4). Checking a claimed solution is a computation.
    dict(id="strang_2_1_p1",
         statement="theorem identity_system (x y z : Int) "
                   "(hx : x = 2) (hy : y = 3) (hz : z = 4) : "
                   "x + 0*y + 0*z = 2 ∧ 0*x + y + 0*z = 3 ∧ "
                   "0*x + 0*y + z = 4",
         gold="by subst hx; subst hy; subst hz; decide",
         latex=r"Strang 2.1.1: the system $x=2$, $y=3$, $z=4$ "
               r"satisfies $x+0y+0z=2$, $0x+y+0z=3$, $0x+0y+z=4$.",
         topic="strang", source="Strang 5th ed., Problem Set 2.1, #1"),
    # Strang 2.1, problem 2: scaling the equations by 2, 3, 4 leaves the
    # solution unchanged - the same point satisfies the scaled system.
    dict(id="strang_2_1_p2",
         statement="theorem scaled_system (x y z : Int) "
                   "(hx : x = 2) (hy : y = 3) (hz : z = 4) : "
                   "2*x = 4 ∧ 3*y = 9 ∧ 4*z = 16",
         gold="by subst hx; subst hy; subst hz; decide",
         latex=r"Strang 2.1.2: multiplied by $2,3,4$ the equations "
               r"$x=2$, $y=3$, $z=4$ become $2x=4$, $3y=9$, $4z=16$; "
               r"the solution is unchanged.",
         topic="strang", source="Strang 5th ed., Problem Set 2.1, #2"),
    # Strang 2.1, problem 1 (column picture): two of column 1, three of
    # column 2 and four of column 3 give b = (2, 3, 4).
    dict(id="strang_2_1_columns",
         statement="theorem column_picture : "
                   "2*(1:Int) + 3*0 + 4*0 = 2 ∧ "
                   "2*0 + 3*1 + 4*0 = 3 ∧ "
                   "2*0 + 3*0 + 4*1 = 4",
         gold="by decide",
         latex=r"Strang 2.1.1 (column picture): $2$ times column 1 plus "
               r"$3$ times column 2 plus $4$ times column 3 of $I$ is "
               r"$b = (2,3,4)$.",
         topic="strang", source="Strang 5th ed., Problem Set 2.1, #1"),
    # Strang 2.1, problems 9-14: Ax by dot products of the rows. The
    # exercise text's matrices do not survive text extraction, so the
    # standard dot-product definition carries the exercise's operation.
    dict(id="strang_2_1_dot",
         prelude="def dot2 (a b c d : Int) : Int := a*c + b*d\n",
         statement="theorem dot_product : dot2 1 2 3 4 = 11",
         gold="rfl",
         latex=r"Strang 2.1.9 (dot products): "
               r"$\begin{pmatrix}1&2\end{pmatrix}\cdot"
               r"\begin{pmatrix}3\\4\end{pmatrix} = 11$.",
         topic="strang", source="Strang 5th ed., Problem Set 2.1, #9"),
    # Strang 1.1, problem 6: v = (1, -2, 1) and w = (0, 1, -1) each have
    # components adding to zero.
    dict(id="strang_1_1_p6",
         statement="theorem components_sum : "
                   "(1 : Int) + (-2) + 1 = 0 ∧ (0 : Int) + 1 + (-1) = 0",
         gold="by decide",
         latex=r"Strang 1.1.6: for $v=(1,-2,1)$ and $w=(0,1,-1)$ the "
               r"components add to $0$.",
         topic="strang", source="Strang 5th ed., Problem Set 1.1, #6"),
    # Strang 2.1, problem 5: the first two equations determine the third;
    # a point on the line solves all three (infinitely many solutions).
    dict(id="strang_2_1_p5",
         statement="theorem line_solution (x y z : Int) "
                   "(h1 : x + y + z = 2) (h2 : x + 2*y + z = 3) : "
                   "2*x + 3*y + 2*z = 5",
         gold="by omega",
         latex=r"Strang 2.1.5: the first two equations $x+y+z=2$ and "
               r"$x+2y+z=3$ imply the third $2x+3y+2z=5$.",
         topic="strang", source="Strang 5th ed., Problem Set 2.1, #5"),
    # Determinants, chapter 5: the 2 by 2 formula, on concrete entries.
    dict(id="strang_5_det",
         prelude="def det2 (a b c d : Int) : Int := a*d - b*c\n",
         statement="theorem determinant : det2 1 2 3 4 = -2",
         gold="rfl",
         latex=r"Strang ch. 5 (determinant): "
               r"$\det\begin{pmatrix}1&2\\3&4\end{pmatrix} = -2$.",
         topic="strang", source="Strang 5th ed., ch. 5, 2 by 2 formula"),
]

LATEX_ITEMS = [
    dict(id="stewart_2_3_limit",
         latex=r"Stewart 2.3: $\lim_{x\to 3}\frac{x^2-9}{x-3} = 6$.",
         answer="6",
         source="Stewart 7th ed., ch. 2.3 (limit laws)"),
    dict(id="stewart_3_1_deriv",
         latex=r"Stewart 3.1: if $f(x) = x^2$, then $f'(3) = 6$.",
         answer="6",
         source="Stewart 7th ed., ch. 3.1 (derivative at a point)"),
    dict(id="stewart_2_1_limit",
         latex=r"Stewart 2.1: $\lim_{x\to 2}(3x^2+2) = 14$.",
         answer="14",
         source="Stewart 7th ed., ch. 2.1 (limits from tables)"),
]


def by_id():
    return {item["id"]: item for item in LEAN_ITEMS}


def check_golds(verbose=True):
    """Compile every book gold; a corpus item that fails is a bug."""
    bad = []
    for item in LEAN_ITEMS:
        src = mathdata.candidate_source(item, item["gold"])
        r = leancheck.compile_lean(src)
        if verbose:
            print("%-18s %-6s %s" % (item["id"], "ok" if r["ok"] else "FAIL",
                                     "" if r["ok"] else r["errors"][:1]))
        if not r["ok"]:
            bad.append(item["id"])
    return bad


if __name__ == "__main__":
    bad = check_golds()
    print("MATHBOOK-DONE %d/%d gold proofs compile, %d LaTeX-only items "
          "(Lean tier for them is mathcomplex.py)"
          % (len(LEAN_ITEMS) - len(bad), len(LEAN_ITEMS), len(LATEX_ITEMS)))
    sys.exit(1 if bad else 0)
