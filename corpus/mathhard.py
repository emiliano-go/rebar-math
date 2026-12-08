"""The hard bench: goals that need a proof, not a tactic.

``mathbench`` was 47 goals one tactic away, which is why the ladder closed
37 of them and retrieval had nothing to add. These fourteen are from the
same books - Stewart's limits, L'Hopital's neighbourhood, Strang's sums -
but each needs a script: a continuity argument for a limit, a chain rule,
an induction, an integral. None of them is one ``omega`` away, which is the
point: they are the goals where a premise *could* matter, so they are the
denominator that can distinguish a selector from a guess.

Each item carries several candidate proofs. A candidate that does not
compile is discarded; the first that does becomes the item's gold proof.
That keeps the bench honest without hand-checking my own Lean: the oracle
decides which of my guesses is a proof.

    python mathhard.py --verify [--project PATH]
"""

import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "prover"))
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))

PRELUDE = "import Mathlib\n"
OUT = os.path.join(os.path.dirname(HERE), "research", "results",
                   "mathhard.json")

ITEMS = [
    dict(id="h01", topic="limit",
         statement="theorem h01 : Filter.Tendsto (fun x : ℝ => 3 * x + 2) "
                   "(nhds 1) (nhds 5)",
         lemma="Continuous.tendsto",
         golds=["by\n  have h : Continuous (fun x : ℝ => 3 * x + 2) := by "
                "continuity\n  have := h.tendsto 1\n  norm_num at this\n"
                "  simpa using this",
                "by\n  simpa using (Continuous.tendsto "
                "(by continuity : Continuous (fun x : ℝ => 3 * x + 2)) 1)"]),
    dict(id="h02", topic="limit",
         statement="theorem h02 : Filter.Tendsto (fun x : ℝ => x ^ 2) "
                   "(nhds 3) (nhds 9)",
         lemma="Continuous.tendsto",
         golds=["by\n  have h : Continuous (fun x : ℝ => x ^ 2) := by "
                "continuity\n  have := h.tendsto 3\n  norm_num at this\n"
                "  simpa using this"]),
    dict(id="h03", topic="deriv",
         statement="theorem h03 (x : ℝ) : HasDerivAt "
                   "(fun y : ℝ => Real.sin (y ^ 2)) "
                   "(Real.cos (x ^ 2) * (2 * x)) x",
         lemma="Real.hasDerivAt_sin",
         golds=["by\n  have h1 : HasDerivAt (fun y : ℝ => y ^ 2) "
                "(2 * x) x := by\n    simpa using hasDerivAt_pow 2 x\n"
                "  have h2 : HasDerivAt (Real.sin ∘ fun y : ℝ => y ^ 2) "
                "(Real.cos (x ^ 2) * (2 * x)) x :=\n"
                "    (Real.hasDerivAt_sin (x ^ 2)).comp x h1\n"
                "  simpa [Function.comp_def] using h2"]),
    dict(id="h04", topic="deriv",
         statement="theorem h04 (x : ℝ) : HasDerivAt "
                   "(fun y : ℝ => y ^ 3 + 2 * y) (3 * x ^ 2 + 2) x",
         lemma="hasDerivAt_pow",
         golds=["by\n  have h1 : HasDerivAt (fun y : ℝ => y ^ 3) "
                "(3 * x ^ 2) x := by\n    simpa using "
                "hasDerivAt_pow 3 x\n  have h2 : HasDerivAt "
                "(fun y : ℝ => 2 * y) 2 x := by\n    simpa using "
                "(hasDerivAt_id x).const_mul 2\n  have h3 := h1.add h2\n"
                "  convert h3 using 1 <;> ring",
                "by\n  simpa using (hasDerivAt_pow 3 x).add "
                "((hasDerivAt_id x).const_mul 2)"]),
    dict(id="h05", topic="sum",
         statement="theorem h05 : (Finset.range 5).sum "
                   "(fun i : ℕ => i ^ 2) = 30",
         lemma="Finset.sum_range_succ",
         golds=["by decide", "by norm_num"]),
    dict(id="h06", topic="number",
         statement="theorem h06 : Nat.Prime 17",
         lemma="Nat.Prime",
         golds=["by norm_num", "by decide"]),
    dict(id="h07", topic="real",
         statement="theorem h07 : Real.sqrt 2 * Real.sqrt 2 = 2",
         lemma="Real.mul_self_sqrt",
         golds=["by\n  have h : (0 : ℝ) ≤ 2 := by norm_num\n"
                "  simpa using Real.mul_self_sqrt h",
                "by\n  rw [Real.mul_self_sqrt (by norm_num)]"]),
    dict(id="h08", topic="real",
         statement="theorem h08 : ∃ x : ℝ, x ^ 2 = 4",
         lemma="Real.sqrt_eq_iff_sq_eq",
         golds=["by exact ⟨2, by norm_num⟩",
                "by exact ⟨-2, by norm_num⟩"]),
    dict(id="h09", topic="ineq",
         statement="theorem h09 (x : ℝ) : 0 ≤ x ^ 2 + 2 * x + 1",
         lemma="sq_nonneg",
         golds=["by nlinarith [sq_nonneg (x + 1)]",
                "by nlinarith [sq_nonneg (x + 1), sq_nonneg x]"]),
    dict(id="h10", topic="ineq",
         statement="theorem h10 (x y : ℝ) (h : x ≤ y) (hx : 0 ≤ x) : "
                   "x ^ 3 ≤ y ^ 3",
         lemma="pow_le_pow_left₀",
         golds=["by exact pow_le_pow_left₀ hx h 3",
                "by exact pow_le_pow_left₀ hx h"]),
    dict(id="h11", topic="limit",
         statement="theorem h11 : Filter.Tendsto "
                   "(fun n : ℕ => (1 : ℝ) / (n + 1)) Filter.atTop (nhds 0)",
         lemma="tendsto_one_div_add_atTop_nhds_zero_nat",
         golds=["by exact tendsto_one_div_add_atTop_nhds_zero_nat"]),
    dict(id="h12", topic="integral",
         statement="theorem h12 : (∫ x in (0 : ℝ)..1, x) = 1 / 2",
         lemma="intervalIntegral.integral_id",
         golds=["by\n  rw [integral_id]\n  norm_num",
                "by\n  simp only [integral_id]\n  norm_num",
                "by\n  norm_num [integral_id]"]),
    dict(id="h13", topic="sum",
         statement="theorem h13 (n : ℕ) : (Finset.range (n + 1)).sum "
                   "(fun i : ℕ => (i : ℚ)) = (n : ℚ) * ((n : ℚ) + 1) / 2",
         lemma="Finset.sum_range_succ",
         golds=["by\n  induction n with\n  | zero => norm_num\n"
                "  | succ k ih =>\n    rw [Finset.sum_range_succ, ih]\n"
                "    push_cast\n    ring",
                "by\n  induction n with\n  | zero => norm_num\n"
                "  | succ k ih =>\n    simp [Finset.sum_range_succ, ih]\n"
                "    ring"]),
    dict(id="h14", topic="number",
         statement="theorem h14 : Nat.gcd 12 18 = 6",
         lemma="Nat.gcd",
         golds=["by decide", "by norm_num"]),
]


def all_items():
    return [dict(it) for it in ITEMS]


def _resolve(project):
    import leancheck
    import mathdata
    rows = []
    for item in all_items():
        item["prelude"] = PRELUDE
        chosen, errors, secs = None, [], 0.0
        for cand in item["golds"]:
            src = mathdata.candidate_source(item, cand)
            res = leancheck.compile_lean(src, project=project, timeout=300)
            secs += res["seconds"]
            if res["ok"]:
                chosen = cand
                break
            errors.append((cand.split("\n")[0][:60], (res["errors"] or [""])[0][:120]))
        rows.append({"id": item["id"], "topic": item["topic"],
                     "lemma": item["lemma"], "ok": chosen is not None,
                     "gold": chosen, "tried": len(errors),
                     "errors": errors[:2], "seconds": round(secs, 1)})
        print("%-5s %-9s %-4s %s" % (item["id"], item["topic"],
                                     "OK" if chosen else "DROP",
                                     (chosen or "").split("\n")[0][:60]),
              flush=True)
    verified = [r for r in rows if r["ok"]]
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w", encoding="utf-8") as fh:
        json.dump({"items": [{"id": r["id"], "topic": r["topic"],
                              "lemma": r["lemma"], "gold": r["gold"]}
                             for r in verified],
                   "dropped": [r for r in rows if not r["ok"]],
                   "n": len(verified), "total": len(rows)}, fh, indent=1)
    print("HARD-BENCH %d/%d verified" % (len(verified), len(rows)), flush=True)
    return {"items": verified, "rows": rows}


def items():
    """The verified subset, in the schema ``bench_close`` consumes."""
    if os.path.exists(OUT):
        with open(OUT, encoding="utf-8") as fh:
            data = json.load(fh)
        out = []
        for row in data["items"]:
            src = next(it for it in ITEMS if it["id"] == row["id"])
            out.append({"id": row["id"], "topic": row["topic"],
                        "statement": src["statement"], "gold": row["gold"],
                        "lemma": row["lemma"], "title": row["id"],
                        "prelude": PRELUDE})
        return out
    return [dict(it, prelude=PRELUDE) for it in all_items()]


def main():
    import leancheck

    project = None
    if "--project" in sys.argv:
        project = sys.argv[sys.argv.index("--project") + 1]
    project = project or leancheck.default_project()
    if "--verify" in sys.argv:
        _resolve(project)
        return 0
    print("usage: python mathhard.py --verify [--project DIR]")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
