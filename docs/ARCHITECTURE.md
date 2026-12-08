# REBAR-math architecture

Proof generation over the REBAR byte model: a 3.1M-param byte LM attempts
Lean 4 proofs, the compiler judges them, and the diagnostics go back into
the next prompt. This document states the architecture of the branch - the
seam, the core it stands on, the oracle, the corpora, the loop, the LaTeX
output, and the verification gates.

## 1. Dependency on the base

The standard branch is the `rebar` repo, pinned here as the `vendor/rebar`
submodule, and it owns the model, the loop, the copy machinery, and the
product organ. Nothing here forks it.

**One seam.** `core.py` resolves the base checkout - `REBAR_HOME`, then
`vendor/rebar`, then a sibling `../rebar` - and puts both base layouts on
`sys.path`: `model/` and `research/scripts/` after the base's 08/12
restructure, the flat root and `research/` before it, plus the sibling
`eclipse/src` for `byte_agent`. It re-exports what the branch uses:
`Rebar5/6/7`, `RebarLoop`, the copyfix2 machinery, the shard loaders, the
checkpoint constants, and the two loaders plus `decode`. Every script
imports through it; a core change lands in one place.

A candidate is skipped, with the reason kept in `REBAR_SKIPPED`, when it
predates the `model/` layout, so a pin left behind an old base commit cannot
shadow a working checkout and fail with a bare import error; `REBAR_SOURCE`
names the one in use. `textshards` is imported optionally for the same
reason both layouts are handled: the base dropped that module in the 08/12
restructure, and only the training corpus builders need a shard loader, so
the model, decoder and eval paths stay importable.

**Keeping in sync.** `git submodule update --remote vendor/rebar` moves the
pin; commit the gitlink to adopt it.

**No copied file.** This branch owns no core file: generation goes through
`core.decode`, and `model/sync_test.py` proves every core module actually
loads from the checkout `core.REBAR` resolved, so a stale pin or a stray
local copy cannot shadow the base.

**Layout.** Same shape as the base: `model/` for the seam and its guards,
`corpus/` for the problems, `prover/` for the oracle and the pipeline,
`research/` for the benches and their `results/`, `docs/` for this record, and
`vendor/rebar` for the pinned base. Each package carries a README with its
module table, and every suite sits next to what it tests.

## 2. The core

- `Rebar7` (`v7.py` in the base) is `Rebar6` with the copy gate folded in;
  `forward()` keeps the plain-logits contract, `forward_mixed()` does
  streaming retrieval, gating, and exact log-space mixing in-model.
- The copy machinery is **copyfix2**: `ByteIndex`, `CopyGate`,
  `stream_hits` with sub-chunk store/retrieve timing, and the mixing
  helpers.
- Checkpoints: `models/rebar8_v7.pt` ships in the repository (base + gate in
  one state dict) and is the default, `rebar8_v6_clean.pt` is the clean base.
  `REBAR_MODEL_DIR` overrides the directory. There is no fallback path
  belonging to one machine, because that is how a clone came to have no model.

**Seam policy.** `load_model` always builds `Rebar7`: a v7 checkpoint comes
back with its trained gate, a v6 checkpoint leaves `copy_gate` at identity.

## 3. The oracle

`leancheck.compile_lean(src, project=None)` writes the source to a temp file
and runs it:

| mode | command | used for |
|---|---|---|
| core | `~/.elan/bin/lean <file>` | `mathdata` (Nat / Int / Bool / Prop / List) and `mathbook` |
| project | `<elan>/lake env lean <file>` in the Mathlib checkout | `mathcomplex` (reals, limits, derivatives) |

It returns `{"ok", "available", "errors", "warnings", "exit", "seconds"}`.
Only `error:` diagnostics fail a candidate - except that `sorry` and `admit`
never pass, because Lean merely warns about those and a placeholder would
otherwise read as a proof. The toolchain is resolved by path, not PATH: the
host's `/usr/bin/elan` is the ELAN annotation app, a different program.

## 4. Corpora

| module | tier | verification |
|---|---|---|
| `corpus/mathdata.py` | 16 core-Lean theorems (Nat arithmetic, Int, Bool, Prop logic, List) | every gold recompiled by `check_golds` |
| `corpus/mathbook.py` | Strang *Linear Algebra* 5th ed. (Problem Sets 1.1, 2.1) and Stewart *Calculus* 7th ed., transcribed; the integer-arithmetic exercises encoded in Lean, the calculus wording kept in `LATEX_ITEMS` | golds recompiled; provenance on every item |
| `corpus/mathcomplex.py` | the same books' real-number statements (`import Mathlib`), 6 items | `check_golds` accepts the first candidate gold that compiles and writes `research/results/mathcomplex.json`; only verified statements reach the loop |

Items carry `id`, `statement` (a full Lean signature), `gold`, `latex`
(the typeset statement), `prelude` (imports/definitions), and `source`
(the exercise cited). Items are contexts the model is conditioned on - the
same role the FastAPI repository plays in the codegen branch.

## 5. The loop and the output

`prover/mathrepair.py` runs rounds x candidates per item:

1. build the prompt - `mathdata.prompt_for` (statement, ending where the
   proof goes) or `mathdata.repair_prompt` (statement + failed attempt +
   Lean's own diagnostics, first six lines);
2. sample `bytes` bytes from the v7 model (`topk=0` greedy first, then
   `--topk` sampling at `--temperature`);
3. wrap the continuation into Lean (`mathdata.candidate_source`), so an
   empty continuation stays a parse error instead of inheriting a proof;
4. ask the oracle; a pass ends the item, a failure feeds the next round.

`--oneshot` prefixes a related item's worked proof: the copy-source
condition, testing whether the copy gate carries a proof shape over.

Output is LaTeX, not markdown: `latexout.render_report` writes a standalone
`report.tex` with the statement, the gold, every attempt, the diagnostics,
per-item verdicts and a summary table; `pdflatex` makes the PDF. Model
attempts go through `ascii_safe` for the verbatim listings, since the
corpus carries mathematical unicode. Each run also writes `results.jsonl`
and `summary.json`.

## 6. The codegen harness is not here

The corpus builders, probe batteries, SFT entry point, eval harness, endpoint
gates, diagnostics, `obindex.py`, `slot_editor.py`, `widen_test.py` and
`mem_tokens.py` arrived with the fork from `../rebar-code/` and stayed there,
where they are owned and tested. This branch keeps only the pieces it
measures: the oracle, the corpora, the proof pipeline and the LaTeX layer.

## 7. Verification

| check | what it proves |
|---|---|
| `gates_test.py` | the oracle accepts a real proof and refuses a placeholder; every core and book gold compiles; prompt shapes (prelude, `:=` ending, empty attempt stays empty); the LaTeX report is ASCII-clean and a complete document |
| `corpus/mathdata.py` / `corpus/mathbook.py` / `corpus/mathcomplex.py` | each corpus recompiles its own golds, runnable standalone |
| `model/core_test.py` | the seam loads both checkpoint generations and the gate behaves |
| `model/sync_test.py` | every seam export resolves, and every core module loads from the resolved base |
