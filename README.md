# REBAR-math — the math branch

Proof generation over the REBAR byte model, checked by Lean 4: the
question is whether a copy-and-rename byte machine can do mathematics -
state a theorem, attempt a proof, read the compiler's complaint, and try
again - the way the codegen branch does it for code.

The model and the personal-tool organ live in **`../rebar/`** (the
standard branch). Scripts import the core through **`core.py`**, the single
seam; the architecture of record is `docs/ARCHITECTURE.md`. This branch is
forked from `../rebar-code/` and keeps its codegen harness (corpus
builders, probe batteries, SFT, eval) as the inherited instrument set.

The core is **v7**: `Rebar7` folds the copy gate into the model, and one
checkpoint (`/data/ornith-byte/rebar8_v7.pt`) carries base + gate. The
default decoder is `core.decode` - greedy/top-k byte continuation with the
streaming copy index carried across steps.

## The math layer

| Piece | What it is |
|---|---|
| `mathdata.py` | Core corpus: 16 theorems in core Lean (Nat / Int / Bool / Prop / List), each with a gold proof the oracle re-checks on demand |
| `mathbook.py` | Book corpus: exercises transcribed from Strang, *Linear Algebra*, 5th ed. (Problem Sets 1.1, 2.1) and Stewart, *Calculus*, 7th ed., with the Lean encoding of the integer-arithmetic ones and the book wording kept for the rest |
| `mathcomplex.py` | Complex tier: the same books' calculus and real-algebra statements over the reals, checked with **Mathlib** (`project=/home/eclipse/mathlib4`); a statement is offered to the loop only after one of its candidate gold proofs compiles |
| `leancheck.py` | The oracle: compile one source with `lean` (core) or `lake env lean` (Mathlib project), return structured diagnostics. `sorry`/`admit` never pass |
| `mathrepair.py` | The recursive loop: rounds x candidates x bytes, statement-conditioned generation, Lean diagnostics fed back into the next prompt, JSONL log plus a LaTeX report |
| `latexout.py` | The output layer: every run renders to a standalone `report.tex` (no markdown); `pdflatex` produces the PDF |
| `test_math.py` | Branch guards: oracle accepts a real proof and refuses a placeholder, every corpus gold compiles, prompt shapes, the LaTeX layer survives unicode |

The prompt shapes are the experiment. The bare condition gives the
statement and stops where the proof goes. `--oneshot` puts a related worked
example in front of the task: the branch's hypothesis is that the copy gate
can carry a proof over from a similar shape even though the model has never
seen Lean.

## Running it

```
python mathdata.py                 # verify the 16 core gold proofs
python mathbook.py                 # verify the book gold proofs
python test_math.py                # the whole guard suite
python mathrepair.py --rounds 3 --candidates 2 --bytes 120 \
       --out runs/mathA --latex    # the bare condition
python mathrepair.py --oneshot ... # with a worked example in front
python mathrepair.py --corpus book --rounds 2 --candidates 2 --bytes 96 \
       --out runs/mathC --latex
python mathrepair.py --corpus complex --project /home/eclipse/mathlib4 \
       --rounds 1 --candidates 1 --bytes 96 --out runs/mathD --latex
pdflatex runs/mathA/report.tex     # the PDF the branch delivers
```

Every run writes `results.jsonl` (one record per item per round),
`summary.json`, `report.tex`, and a per-item line on stdout. The loop never
prompts the model with anything it did not generate: repair text is the
statement, the failed attempt, and Lean's own diagnostics.

## What the runs measured (07/12/26)

| run | corpus | statements | proved | attempts | copy-gate bytes copied | wall |
|---|---|---|---|---|---|---|
| `mathA` | core, bare prompt | 6 | 0 | 24 | 991 | 260 s |
| `mathB` | core, worked example in front | 6 | 0 | 24 | 1017 | 313 s |
| `mathC` | Strang/Stewart items | 7 | 0 | 28 | 1282 | 350 s |
| `mathD` | Mathlib tier | 5 | 0 | 5 | 426 | 46 s |

24 statements, 81 attempts, **0 compile**; no item improved between round 1
and round 2. The copy gate fires, but what it copies is Python and JSON
fragments (`"modifiers .py ();`, `for =`) or nothing at all. A worked
example in the prompt does not make it emit the example's proof - the
gate's register for a proof is the wrong part of the context.

The corpora are real: every gold in `mathdata`, `mathbook` and
`mathcomplex` compiles under the oracle, including Mathlib statements
(`ring`, `pow_pos`, `norm_num`, a limit law, `hasDerivAt_pow`). So the
failure is the model's, not the harness's. `runs/math{A,B,C,D}/report.tex`
and the compiled PDFs carry every attempt with its Lean diagnostics.

## The inherited codegen harness

`codegen_corpus.py`, `codegen_corpus2.py`, `codegen_corpus3.py` (corpus
builders v1-v3), `build_probes3.py`, `codegen_probes2.py`,
`codegen_samples_to_jsonl.py`, `codegen_sft.py`, `codegen_eval.py`,
`codegen_gates.py`, `codegen_diag.py`, `codegen_diag2.py`, `obindex.py`,
`slot_editor.py`, `widen_test.py`, `mem_tokens.py` - all from
`../rebar-code/`, unchanged, and still verified by `test_core.py`,
`test_copyfix2.py` and `test_sync.py`.

## Environment

Lean 4.36 (core) through elan, Mathlib in `/home/eclipse/mathlib4`
(toolchain `v4.37.0-rc2`), TeX Live for the PDFs. The host's
`/usr/bin/elan` is the ELAN annotation app, not Lean's toolchain manager;
`leancheck` resolves `~/.elan/bin/lean` by path.
