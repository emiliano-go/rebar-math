"""A wider retrieval bench: 47 goals, each one lemma away from closure.

The 8-statement eval in ``premise`` was enough to see the encoder fix the
two derivative misses and too small to trust a difference of one item. This
bench is the same kind of pair - a goal, and the single lemma whose
statement proves it - widened across Nat, Int, List, Set, Function, real
analysis and Finset, so recall@5 has a denominator worth quoting.

Two rules keep the number honest. The theorem names are neutral (``b07``,
not ``b_nat_mul_comm``): a name that echoes the gold would leak it into the
query, and the retrievers see the whole statement. And every pair is
verified with the oracle before it counts - the gold proof is compiled
against Mathlib and a pair that does not compile is dropped, not shipped
(the codegen branch's verify-or-drop rule, which caught two wrong golds in
``mathlemma``).

Usage:
    python mathbench.py --verify [--project PATH]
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
                   "mathbench.json")

ITEMS = [
    # Nat
    {"id": "b01", "topic": "nat", "lemma": "Nat.add_comm",
     "statement": "theorem b01 (a b : ℕ) : a + b = b + a",
     "gold": "by exact Nat.add_comm a b"},
    {"id": "b02", "topic": "nat", "lemma": "Nat.add_assoc",
     "statement": "theorem b02 (a b c : ℕ) : a + b + c = a + (b + c)",
     "gold": "by exact Nat.add_assoc a b c"},
    {"id": "b03", "topic": "nat", "lemma": "Nat.mul_comm",
     "statement": "theorem b03 (a b : ℕ) : a * b = b * a",
     "gold": "by exact Nat.mul_comm a b"},
    {"id": "b04", "topic": "nat", "lemma": "Nat.mul_one",
     "statement": "theorem b04 (n : ℕ) : n * 1 = n",
     "gold": "by exact Nat.mul_one n"},
    {"id": "b05", "topic": "nat", "lemma": "Nat.one_mul",
     "statement": "theorem b05 (n : ℕ) : 1 * n = n",
     "gold": "by exact Nat.one_mul n"},
    {"id": "b06", "topic": "nat", "lemma": "Nat.add_zero",
     "statement": "theorem b06 (n : ℕ) : n + 0 = n",
     "gold": "by exact Nat.add_zero n"},
    {"id": "b07", "topic": "nat", "lemma": "Nat.zero_add",
     "statement": "theorem b07 (n : ℕ) : 0 + n = n",
     "gold": "by exact Nat.zero_add n"},
    {"id": "b08", "topic": "nat", "lemma": "Nat.mul_zero",
     "statement": "theorem b08 (n : ℕ) : n * 0 = 0",
     "gold": "by exact Nat.mul_zero n"},
    {"id": "b09", "topic": "nat", "lemma": "pow_two",
     "statement": "theorem b09 (n : ℕ) : n ^ 2 = n * n",
     "gold": "by exact pow_two n"},
    {"id": "b10", "topic": "nat", "lemma": "pow_zero",
     "statement": "theorem b10 (n : ℕ) : n ^ 0 = 1",
     "gold": "by exact pow_zero n"},
    {"id": "b11", "topic": "nat", "lemma": "Nat.lt_succ_self",
     "statement": "theorem b11 (n : ℕ) : n < n + 1",
     "gold": "by exact Nat.lt_succ_self n"},
    {"id": "b12", "topic": "nat", "lemma": "Nat.le_add_right",
     "statement": "theorem b12 (n m : ℕ) : n ≤ n + m",
     "gold": "by exact Nat.le_add_right n m"},
    {"id": "b13", "topic": "nat", "lemma": "Nat.add_mul",
     "statement": "theorem b13 (a b c : ℕ) : (a + b) * c = a * c + b * c",
     "gold": "by exact Nat.add_mul a b c"},
    {"id": "b14", "topic": "nat", "lemma": "Nat.mul_add",
     "statement": "theorem b14 (a b c : ℕ) : a * (b + c) = a * b + a * c",
     "gold": "by exact Nat.mul_add a b c"},
    {"id": "b15", "topic": "nat", "lemma": "dvd_mul_right",
     "statement": "theorem b15 (a b : ℕ) : a ∣ b * a",
     "gold": "by simp"},
    # Int
    {"id": "b16", "topic": "int", "lemma": "Int.add_comm",
     "statement": "theorem b16 (a b : ℤ) : a + b = b + a",
     "gold": "by exact Int.add_comm a b"},
    {"id": "b17", "topic": "int", "lemma": "Int.mul_comm",
     "statement": "theorem b17 (a b : ℤ) : a * b = b * a",
     "gold": "by exact Int.mul_comm a b"},
    {"id": "b18", "topic": "int", "lemma": "neg_neg",
     "statement": "theorem b18 (a : ℤ) : -(-a) = a",
     "gold": "by exact neg_neg a"},
    {"id": "b19", "topic": "int", "lemma": "sub_eq_add_neg",
     "statement": "theorem b19 (a b : ℤ) : a - b = a + -b",
     "gold": "by exact sub_eq_add_neg a b"},
    # List
    {"id": "b20", "topic": "list", "lemma": "List.append_nil",
     "statement": "theorem b20 (l : List α) : l ++ [] = l",
     "gold": "by exact List.append_nil l"},
    {"id": "b21", "topic": "list", "lemma": "List.nil_append",
     "statement": "theorem b21 (l : List α) : [] ++ l = l",
     "gold": "by exact List.nil_append l"},
    {"id": "b22", "topic": "list", "lemma": "List.length_append",
     "statement": "theorem b22 (l₁ l₂ : List α) : "
                  "(l₁ ++ l₂).length = l₁.length + l₂.length",
     "gold": "by exact List.length_append"},
    {"id": "b23", "topic": "list", "lemma": "List.length_reverse",
     "statement": "theorem b23 (l : List α) : l.reverse.length = l.length",
     "gold": "by exact List.length_reverse"},
    {"id": "b24", "topic": "list", "lemma": "List.reverse_reverse",
     "statement": "theorem b24 (l : List α) : l.reverse.reverse = l",
     "gold": "by exact List.reverse_reverse l"},
    {"id": "b25", "topic": "list", "lemma": "List.length_map",
     "statement": "theorem b25 (f : α → β) (l : List α) : "
                  "(l.map f).length = l.length",
     "gold": "by rw [List.length_map]"},
    {"id": "b26", "topic": "list", "lemma": "List.append_assoc",
     "statement": "theorem b26 (l₁ l₂ l₃ : List α) : "
                  "(l₁ ++ l₂) ++ l₃ = l₁ ++ (l₂ ++ l₃)",
     "gold": "by exact List.append_assoc l₁ l₂ l₃"},
    {"id": "b27", "topic": "list", "lemma": "List.map_append",
     "statement": "theorem b27 (f : α → β) (l₁ l₂ : List α) : "
                  "(l₁ ++ l₂).map f = l₁.map f ++ l₂.map f",
     "gold": "by exact List.map_append"},
    # Set
    {"id": "b28", "topic": "set", "lemma": "Set.inter_comm",
     "statement": "theorem b28 (s t : Set α) : s ∩ t = t ∩ s",
     "gold": "by exact Set.inter_comm s t"},
    {"id": "b29", "topic": "set", "lemma": "Set.union_comm",
     "statement": "theorem b29 (s t : Set α) : s ∪ t = t ∪ s",
     "gold": "by exact Set.union_comm s t"},
    {"id": "b30", "topic": "set", "lemma": "Set.inter_self",
     "statement": "theorem b30 (s : Set α) : s ∩ s = s",
     "gold": "by exact Set.inter_self s"},
    {"id": "b31", "topic": "set", "lemma": "Set.mem_inter_iff",
     "statement": "theorem b31 (a : α) (s t : Set α) : "
                  "a ∈ s ∩ t ↔ a ∈ s ∧ a ∈ t",
     "gold": "by exact Set.mem_inter_iff a s t"},
    {"id": "b32", "topic": "set", "lemma": "Set.subset_union_left",
     "statement": "theorem b32 (s t : Set α) : s ⊆ s ∪ t",
     "gold": "by exact Set.subset_union_left"},
    # Function
    {"id": "b33", "topic": "function", "lemma": "Function.Injective.comp",
     "statement": "theorem b33 (f : β → γ) (g : α → β) "
                  "(hf : Function.Injective f) (hg : Function.Injective g) : "
                  "Function.Injective (f ∘ g)",
     "gold": "by exact hf.comp hg"},
    # Real analysis
    {"id": "b34", "topic": "real", "lemma": "Real.sqrt_sq_eq_abs",
     "statement": "theorem b34 (x : ℝ) : Real.sqrt (x ^ 2) = |x|",
     "gold": "by exact Real.sqrt_sq_eq_abs x"},
    {"id": "b35", "topic": "real", "lemma": "Real.sq_sqrt",
     "statement": "theorem b35 (x : ℝ) (h : 0 ≤ x) : Real.sqrt x ^ 2 = x",
     "gold": "by exact Real.sq_sqrt h"},
    {"id": "b36", "topic": "real", "lemma": "Real.exp_add",
     "statement": "theorem b36 (x y : ℝ) : "
                  "Real.exp (x + y) = Real.exp x * Real.exp y",
     "gold": "by exact Real.exp_add x y"},
    {"id": "b37", "topic": "real", "lemma": "Real.sin_neg",
     "statement": "theorem b37 (x : ℝ) : Real.sin (-x) = -Real.sin x",
     "gold": "by exact Real.sin_neg x"},
    {"id": "b38", "topic": "real", "lemma": "Real.cos_neg",
     "statement": "theorem b38 (x : ℝ) : Real.cos (-x) = Real.cos x",
     "gold": "by exact Real.cos_neg x"},
    {"id": "b39", "topic": "real", "lemma": "sq_nonneg",
     "statement": "theorem b39 (x : ℝ) : 0 ≤ x ^ 2",
     "gold": "by exact sq_nonneg x"},
    {"id": "b40", "topic": "real", "lemma": "pow_pos",
     "statement": "theorem b40 (x : ℝ) (h : 0 < x) : 0 < x ^ 2",
     "gold": "by exact pow_pos h 2"},
    {"id": "b41", "topic": "real", "lemma": "hasDerivAt_id",
     "statement": "theorem b41 (x : ℝ) : HasDerivAt (fun y : ℝ => y) 1 x",
     "gold": "by exact hasDerivAt_id x"},
    {"id": "b42", "topic": "real", "lemma": "Real.hasDerivAt_sin",
     "statement": "theorem b42 (x : ℝ) : "
                  "HasDerivAt Real.sin (Real.cos x) x",
     "gold": "by exact Real.hasDerivAt_sin x"},
    {"id": "b43", "topic": "real", "lemma": "Real.hasDerivAt_cos",
     "statement": "theorem b43 (x : ℝ) : "
                  "HasDerivAt Real.cos (-(Real.sin x)) x",
     "gold": "by exact Real.hasDerivAt_cos x"},
    {"id": "b44", "topic": "real", "lemma": "Real.hasDerivAt_exp",
     "statement": "theorem b44 (x : ℝ) : "
                  "HasDerivAt Real.exp (Real.exp x) x",
     "gold": "by exact Real.hasDerivAt_exp x"},
    {"id": "b45", "topic": "real", "lemma": "abs_neg",
     "statement": "theorem b45 (x : ℝ) : |x| = |(-x)|",
     "gold": "by exact (abs_neg x).symm"},
    # Finset
    {"id": "b46", "topic": "finset", "lemma": "Finset.card_range",
     "statement": "theorem b46 (n : ℕ) : (Finset.range n).card = n",
     "gold": "by exact Finset.card_range n"},
    {"id": "b47", "topic": "finset", "lemma": "Finset.mem_range",
     "statement": "theorem b47 (n m : ℕ) : n ∈ Finset.range m ↔ n < m",
     "gold": "by exact Finset.mem_range"},
]


def all_items():
    """The bench in the corpus schema the hybrid already consumes."""
    rows = []
    for item in ITEMS:
        row = dict(item)
        row.setdefault("prelude", PRELUDE)
        row.setdefault("title", item["lemma"])
        rows.append(row)
    return rows


def verified_ids():
    if not os.path.exists(OUT):
        return None
    with open(OUT) as fh:
        return {r["id"] for r in json.load(fh)["verified"]}


def items(verified=True):
    """Only verified pairs, unless the verification has not run yet."""
    done = verified_ids() if verified else None
    rows = all_items()
    if done is None:
        return rows
    return [r for r in rows if r["id"] in done]


def verify(project=None, verbose=True):
    """Compile every gold proof; record what passed and what was dropped."""
    import leancheck
    import mathdata

    project = project or leancheck.default_project()

    verified, dropped = [], []
    for item in all_items():
        src = mathdata.candidate_source(item, item["gold"])
        res = leancheck.compile_lean(src, project=project, timeout=300)
        row = {"id": item["id"], "lemma": item["lemma"], "topic": item["topic"],
               "ok": res["ok"], "seconds": round(res["seconds"], 1),
               "errors": res["errors"][:2]}
        (verified if res["ok"] else dropped).append(row)
        if verbose:
            print("%-4s %-28s %s" % (item["id"], item["lemma"],
                                     "OK" if res["ok"] else "DROP"), flush=True)
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w") as fh:
        json.dump({"verified": verified, "dropped": dropped,
                   "n_verified": len(verified), "n_dropped": len(dropped)},
                  fh, indent=1)
    return {"verified": verified, "dropped": dropped}


def main(argv):
    ap_project = None
    if "--project" in argv:
        ap_project = argv[argv.index("--project") + 1]
    if "--verify" in argv:
        out = verify(project=ap_project)
        print("VERIFIED %d/%d  dropped: %s" % (
            len(out["verified"]), len(out["verified"]) + len(out["dropped"]),
            ", ".join(r["id"] for r in out["dropped"]) or "none"))
        return 0
    rows = all_items()
    print("bench: %d items, %d verified" % (
        len(rows), len(items())))
    for item in rows[:5]:
        print("  %-4s %-26s %s" % (item["id"], item["lemma"],
                                   item["statement"][:60]))
    print("  ...")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
