# REBAR-math

Proof generation over the REBAR byte model, judged by Lean 4. The question is
whether a copy-and-rename byte machine can do mathematics: state a theorem,
attempt a proof, read the compiler's complaint, and try again, the way the
codegen branch does it for code.

The answer this branch measured is a clear no, and the negative result is the
most useful thing in it. 24 statements, 81 attempts, 0 compile. The pipeline
built around the model is what works: a deterministic tactic ladder closes 27
of 28 statements, and a search stage takes a 14 goal bench from 6 to 11 and a
47 pair bench from 44 to 47, without the model contributing a single proof.

The model lives in the **base repo, `rebar`**, pinned here as the
**`vendor/rebar` submodule** so a clone builds the same core the branch was
measured against. Scripts import it through **`model/core.py`**, the single
seam: it prefers the submodule, falls back to a sibling `../rebar` checkout or
`REBAR_HOME`, records which checkout it used (`REBAR_SOURCE`) and which it
skipped and why (`REBAR_SKIPPED`). The architecture of record is
[`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md); the dated numbers are in
[`docs/MEASUREMENTS.md`](docs/MEASUREMENTS.md).

## What it is good at

- **Corpora whose golds are machine checked.** 16 core statements, 7
  transcribed from Strang and Stewart, 14 script goals from the hard bench, 47
  verified pairs, 5 over the reals with Mathlib, 8 in the lemma tier. An item
  is offered to any stage only after its gold proof compiles, so a broken gold
  cannot pass for a model success.
- **An oracle that refuses placeholders.** [`prover/leancheck.py`](prover/leancheck.py)
  returns structured diagnostics, runs core Lean or `lake env lean` inside a
  Mathlib project, and treats `sorry` and `admit` as no proof at all.
- **A ladder that closes most core Lean.** 13 generic tactics in a fixed
  order, one oracle call per rung, first close wins, no model anywhere:
  **27 of 28** statements at 3.2 s each ([`prover/tactics.py`](prover/tactics.py)).
- **A search stage paid only by what the cheap stages fail.** `gcongr`,
  `bound`, `apply?`, `exact?`, then `nlinarith` with a hint built from the
  goal's own variables: **6 of 14 to 11 of 14** on the hard bench and **44 of
  47 to 47 of 47** on the pairs ([`prover/hybrid.py`](prover/hybrid.py)).
- **LaTeX as the output.** Every run renders a standalone `report.tex` with
  each attempt and its Lean diagnostics, and `pdflatex` gives the PDF
  ([`prover/latexout.py`](prover/latexout.py)). No markdown in the pipeline.

## What it does not do

- **The byte model writes no Lean that compiles.** 81 attempts across four
  corpus conditions on the committed checkpoint, none compiled; the attempts
  are blank, or Python and JSON fragments: `def`, `names`, `else`, `for =`.
  One pass over the toolchain's own Lean sources fixes the surface and not the
  task: 13 of 48 attempts then parse as Lean, 20 carry a tactic or a
  declaration, and the same six statements still close 0.
- **The model writes pseudocode, and the pseudocode ranks nothing yet.** Take
  the syntax away and the failure goes with it: asked for one word from ten
  rungs - `SIMP`, `GRIND`, `RFL`, ... - the model emitted a legal word 320 of
  320 times and the translator made the Lean, so no attempt could be a syntax
  error ([`prover/rungpick.py`](prover/rungpick.py)). It then learned two of
  the ten, so its 92% hit rate is `simp`'s coverage rather than judgement, and
  on the 27 declarations the first rung misses it closes 1 of 8 at a higher
  cost than a fixed order. The corpus is why: bare `simp` closes 92% of
  held-out Mathlib declarations, so there is nearly nothing to rank
  ([`docs/MEASUREMENTS.md`](docs/MEASUREMENTS.md)).
- **Repair rounds improve nothing.** 0 of 24 items improved between round one
  and round two on the core corpus, and 0 of 14 on the hard bench. A repair
  needs the diagnostics to contain something worth copying, and the model
  never gets that far.
- **A worked example does not transfer.** `--oneshot` puts a gold proof in
  front of the task. The copy gate fires, and copies the statement or a
  fragment, never the proof.
- **The model stage closes nothing.** 6 of 14 on the hard bench is the ladder
  alone. The model adds 0.
- **Embedding retrieval is not a proof source.** On the hard bench, names
  chosen by embedding similarity closed 0 goals; on the pair bench they closed
  3 of 47. Lean's own `apply?` closes 5 hard goals because it unifies against
  the goal instead of comparing 512 numbers.
- **`Tendsto` goals stay open.** h01 and h02 need two plies
  (`have h : Continuous f := by continuity` then `simpa using h.tendsto a`)
  because `continuity` delegates to `aesop` with no real-limit rules
  registered. h11 needs its lemma by name and `exact?` does not reach it
  inside 200,000 heartbeats.
- **No Mathlib, no reals.** The complex tier needs a Mathlib checkout. Core
  Lean cannot state a limit, so a host without that project cannot run those
  five statements at all.
- **No arithmetic comes out of the model, business arithmetic included.** Asked
  `2 + 2 = ` it emits whitespace, and asked for the roi of a ledger it emits
  whitespace too. A money question over a table is answered by
  [`ledger/ask.py`](ledger/ask.py), which reads the words into one of six
  written-down operations and computes in exact decimal: the catalogue
  generalises across domains, the checker is what changes.
- **The default numbers are the committed checkpoint.** `models/rebar8_v7.pt`
  is what every corpus number above was measured on. `training/train.py`
  trains it, and the one-pass Lean measurement is the only number taken from a
  trained checkpoint.

## Quick start

```bash
git clone --recurse-submodules https://github.com/emiliano-go/rebar-math
cd rebar-math
python3 prover/setup.py --smoke     # the model, Lean, Mathlib: what is where
python3 corpus/mathdata.py          # verify the 16 core gold proofs
python3 run_suites.py --heavy       # every suite, the Lean one included
```

The weights are committed (`models/rebar8_v7.pt`, 12 MB), so there is no
download step for the model. A clone is missing two things that are not
Python: Lean, which `prover/setup.py` reports and `--lean` installs through
elan, and Mathlib, which only the complex tier needs and `--mathlib` clones.
Everything runs on CPU; `--venv` builds a private interpreter with torch on a
machine that has none. Paths resolve through `REBAR_MODEL_DIR`,
`REBAR_MATHLIB_PROJECT` and `REBAR_LEAN`, then through this checkout. Step by
step in [`docs/QUICKSTART.md`](docs/QUICKSTART.md), and what each stage can
close in [`docs/MODEL.md`](docs/MODEL.md).

## Use it from a harness

`prover/server.py` speaks MCP over stdio, so a dsh session gets the model as
tools instead of as CLI flags:

| Tool | What it is |
|---|---|
| `math_ask` | read a question in words as the statement it is about, then check it |
| `math_status` | what is installed, with the path of each piece |
| `math_check` | compile Lean source through the oracle |
| `math_ladder` | the tactic ladder: search, and no model |
| `math_prove` | the repair loop: generate, Lean judges, the errors go back in |

`math_ask` is the conversational door. A person asks "is n times 1 still n?",
and `prover/phrase.py` reads the sentence against a fixed catalogue of
encodings: arithmetic over the naturals and the integers, lists, propositions,
the calculus shapes whose answer is a rule rather than a search, and the closed
forms of a sum, which are settled by induction and arrive with the induction
that settles them. The reply quotes the statement it chose, so a wrong reading
arrives as a statement to argue with instead of a verdict to trust:

    You asked: is n times 1 still n?

    I read that as $n \cdot 1 = n$ over $\mathbb{N}$:

    ```lean
    theorem claim (n : Nat) : n * 1 = n
    ```

    Closed by `simp` on try 3 of 3, in 0.4 s, against Mathlib.

The catalogue refuses what it does not know and names the words, because an
unread word belongs to a different theorem and dropping it silently is the one
failure that makes a wrong answer look like a proof. A calculus reading carries
the proof the catalogue knows is standard, so "the derivative of x squared at
3" is compiled rather than asserted.

A reply is a summary in sentences: which rung closed the goal or which round
failed, the Lean that came back, and the diagnostics when it failed, with the
temp file name Lean prefixes stripped off. The same fields travel in
`structuredContent` for a client that wants them as data. The text is
Markdown, so a host that typesets LaTeX shows the formulas instead of the
dollar signs.

`dsh-rebar/scripts/rebar-math-setup.sh` installs the checkout it is served
from, and the row that starts it is in dsh-rebar's
`packages/bundle/web-app/cordis.patch.yml`. A machine without that checkout
fails that row alone, not the harness.

## Business arithmetic

A money question is the same shape as a proof question with one part swapped:
"what is the roi per client for november" has to become an operation on a table,
where the operation comes from a catalogue and the values come from the file.
[`ledger/ask.py`](ledger/ask.py) is that reader, and it sits in this repo on
purpose: what generalises from "is n times one still n" to "what is the roi per
client" is the rename, and the only thing that has to change is the checker,
from a compile to exact decimal arithmetic.

```sh
python3 ledger/ask.py --table ledger/example.csv \
    --ask "what is the roi per client for november"
```

```
You asked: what is the roi per client for november

I read that as roi over client, 2026-11-01 to 2026-11-30.

roi = (gains - expenses) / expenses, profit over cost, so what every unit spent returns.
A ratio of the sums, not the mean of the ratios.

| group | numerator | denominator | roi |
| --- | --- | --- | --- |
| acme | 2,000.00 | 1,000.00 | 200.00% |
| bolt | -300.00 | 900.00 | -33.33% |
| cove | -300.00 | 400.00 | -75.00% |
| all | 1,400.00 | 2,300.00 | 60.87% |

6 row(s) in the window.
```

Six operations are in the catalogue - `roi`, `margin`, `profit`, `revenue`,
`expenses` and `roas` - and every answer prints the formula and the columns it
used, because a number whose definition is hidden is a number nobody can
disagree with. `on ad spend` names the denominator, so the same question
computes against `spend` instead of `expenses` and says which one it chose.

Four rules hold it, the first three the same shape as the prover's: a word the
catalogue cannot place is refused and named (`forecast` is not an operation); a
ratio is the ratio of the sums, never the mean of the ratios; a window is
inclusive at both ends and is echoed back; and money is exact decimal, so 0.10
plus 0.20 is 0.30.

With several tables the question has a source as well as an operation, and
[`ledger/sources.py`](ledger/sources.py) matches it against every header before
a row of money is read. Two tables that both answer is refused rather than
resolved - the same words over two files are two different numbers - so the
reply names both with their sizes and stops. That refusal is the request.

| rows in the chosen table | scan of four tables | answer | peak memory |
|---|---|---|---|
| 200,000 | 0.21 s | 1.0 s | 234 MB |
| 1,000,000 | 0.90 s | 5.5 s | 1.1 GB |

Twenty-three gates on the arithmetic and eighteen on the match, no toolchain
and no model ([`ledger/ask_test.py`](ledger/ask_test.py),
[`ledger/sources_test.py`](ledger/sources_test.py)), with every figure
recomputed by an independent `awk` pass over the same files. The answer holds
the chosen table in memory, so past a few million rows the load has to stream;
that is the next change rather than a claim.

## How it is built

| | |
|---|---|
| Model | `Rebar7`: base plus copy gate, one checkpoint (`rebar8_v7.pt`) |
| Decode | `core.decode`: greedy or top-k byte continuation, copy index carried across steps |
| Vocabulary | 260 byte symbols by identity, no tokenizer |
| Oracle | Lean 4.36 (core) through elan; Mathlib on toolchain `v4.37.0-rc2` |
| Report | `report.tex` per run, `pdflatex` for the PDF |
| Stages | ladder, then retrieved-name templates, then library search |

The prompt shapes are the experiment. The bare condition gives the statement
and stops where the proof goes. `--oneshot` puts a related worked example in
front of the task, on the hypothesis that the copy gate can carry a proof over
from a similar shape. The repair loop hands back the statement, the failed
attempt, and Lean's own diagnostics, and nothing else: the model is never
prompted with text it did not generate.

## Measured

On this machine, 07/12/26 and 08/12/26, current tree. Full tables in
[`docs/MEASUREMENTS.md`](docs/MEASUREMENTS.md).

| Stage | Result |
|---|---|
| Repair loop, 24 statements, 81 attempts | **0 compiled**, 0 improved by a round |
| Tactic ladder, 28 statements | **27 closed** (96.4%), 3.2 s each, no model |
| Model stage, hard bench, 56 attempts | **0 of 14 closed**, 2,692 copy-gate hits, 661 s |
| Ladder plus search, hard bench | **11 of 14**, 292.9 s (6 from the ladder, 5 from search) |
| Ladder plus search, 47 verified pairs | **47 of 47**, 586.5 s (41 ladder, 3 retrieved, 3 search) |
| Oracle round trip | 0.6 s core Lean, 2 to 10 s with Mathlib |

## Layout

Same shape as the base: role packages, one README each, every suite next to
the module it tests.

| Where | What it holds |
|---|---|
| `model/` | The seam onto the base and the two guards, [model/README.md](model/README.md) |
| `corpus/` | The problems in tiers, each gold re-checked by the oracle, [corpus/README.md](corpus/README.md) |
| `prover/` | The oracle and the pipeline that feeds on it, [prover/README.md](prover/README.md) |
| `research/` | The benches, and `results/` with the measurement record, [research/README.md](research/README.md) |
| `ledger/` | A money question over a table, read as one of six operations, [ledger/README.md](ledger/README.md) |
| `gates_test.py` | The branch wide suite: oracle, corpora, prompt shapes, LaTeX layer |
| `docs/` | `ARCHITECTURE.md`, `MODEL.md`, `QUICKSTART.md`, `MEASUREMENTS.md` |
| `vendor/` | The base repo, as the pinned submodule |

Run every suite with `python3 run_suites.py --heavy`, or one directly, for
example `python3 model/sync_test.py`.

## Configuration

| Variable or flag | Effect |
|---|---|
| `REBAR_HOME` | Which base checkout the seam uses, ahead of the submodule |
| `--ckpt` | Which model checkpoint to load, default `rebar8_v7.pt` |
| `--project` | Mathlib project for `lake env lean`, for the complex tier |
| `--corpus` | `math`, `book`, `hard` or `complex` |
| `--rounds`, `--candidates`, `--bytes` | The repair loop's budget |
| `--oneshot` | Put a worked example in front of each statement |
| `LEAN` | Path to the Lean binary, when `~/.elan/bin/lean` is not it |

The host's `/usr/bin/elan` is the ELAN annotation application, not Lean's
toolchain manager, so the oracle resolves `~/.elan/bin/lean` by path.

## Licence

MIT. The corpora transcribe exercises from Strang, *Linear Algebra*, 5th
edition, and Stewart, *Calculus*, 7th edition, in wording short enough to be a
statement of the problem; the Lean encodings are this branch's own.
