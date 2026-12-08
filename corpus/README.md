# corpus

The problems, in tiers. Every item carries a Lean statement, a gold proof, a
LaTeX rendering and a topic; **a gold that does not compile is not an item**,
which is why each module can be run on its own to check itself:

```bash
python3 corpus/mathdata.py      # compiles every gold with the oracle
```

| Module | What it is |
|---|---|
| `mathdata.py` | The core tier: 16 statements from `rfl` to induction, core Lean only. Also owns the prompt builders every loop uses (`prompt_for`, `repair_prompt`, `candidate_source`, `oneshot_prompt`) |
| `mathbook.py` | Book-sourced problems: exercises transcribed from the linear algebra and calculus texts, with the Lean-checkable ones separated from the ones that need Mathlib |
| `mathcomplex.py` | The complex tier: calculus over `ℝ` and limits, each with several gold candidates so the first that the oracle accepts is recorded and the rest are dropped |
| `mathbench.py` | 47 goals, each one lemma away from closing: the retrieval bench |
| `mathhard.py` | 14 goals that need a proof script, not a tactic: the bench the search stage is measured on |
| `mathlemma.py` | Lemma-application statements: the tier the copy path could not do |

`mathcomplex.py` and the Mathlib part of `mathbook.py` want
`lake env lean` inside a Mathlib project; everything else runs on core Lean.
Verified-item lists are written to `research/results/`.

## Import convention

Cross-package imports use the shim at the top of each file:

```python
sys.path.insert(0, os.path.join(HERE, os.pardir, "prover"))
```
