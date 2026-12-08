# prover

The pipeline: check a candidate with Lean, then do something useful with what
Lean said.

| Module | What it is |
|---|---|
| `leancheck.py` | The oracle. `compile_lean(src)` writes a temp file, runs `lean` on it (or `lake env lean` inside a Mathlib project), and returns `{ok, errors, warnings, exit, seconds}`. Refuses `sorry`/`admit` as proofs, so a placeholder can never pass as a success |
| `hybrid.py` | The stages, cheapest first: the tactic ladder, then a retrieved premise inside a running script, then library search (`gcongr`, `bound`, `apply?`, `exact?`, then `nlinarith` with a hint enumerated from the goal's own variables) |
| `tactics.py` | Option C: a symbolic tactic layer that reads the goal, applies the run of tactics that fits, and re-checks after each step |
| `mathrepair.py` | The recursive loop: N candidates over R rounds, with the previous attempt and its diagnostics fed back into the next prompt, logging every round |
| `openbook.py` | Option B: the copy path opened onto a corpus of proven lemmas, so the copy gate can retrieve a proof rather than write one |
| `premise.py` | Premise retrieval by token overlap: the half of option B that survives without embeddings |
| `premise_emb.py` | The same retrieval by embedding, so the two can be compared on one bench |
| `latexout.py` | The report layer: LaTeX with `lstlisting` for the Lean, a findings table, and every non-ASCII symbol in the source typeset through one table rather than transliterated |

## Import convention

Cross-package imports use the shim at the top of each file:

```python
sys.path.insert(0, os.path.join(HERE, os.pardir, "corpus"))
```
