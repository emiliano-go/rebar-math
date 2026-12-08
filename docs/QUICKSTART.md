# Quick start

From a clone to a LaTeX report of a failed proof attempt, on one CPU.

## What you need

| | |
|---|---|
| Python | 3.10 or newer, with torch (a CPU build is enough) |
| Lean | 4.36 through elan, at `~/.elan/bin/lean` |
| Mathlib | a checkout on toolchain `v4.37.0-rc2`, for the complex tier only |
| TeX | `pdflatex`, for the PDF; the `report.tex` is written without it |
| Disk | about 500 MB without Mathlib, 7 GB with it |
| GPU | not needed; every run in the record is CPU |
| Network | only the clone, and the submodule it pulls |

The base model comes in as the `vendor/rebar` submodule, so clone with
`--recurse-submodules` or run `git submodule update --init` afterwards.

The weights are committed at `models/rebar8_v7.pt`, 12 MB, so the model
arrives with the clone: no download, no account, nothing to assemble. The two
things a clone does not carry are Lean and Mathlib, and `prover/setup.py`
reports both with the command that installs each. `REBAR_MODEL_DIR`,
`REBAR_MATHLIB_PROJECT` and `REBAR_LEAN` point the code at other locations when
the defaults do not suit; nothing resolves through a path belonging to the
machine this was written on.

## One command

```bash
git clone --recurse-submodules https://github.com/emiliano-go/rebar-math
cd rebar-math
python3 prover/setup.py --smoke     # model, Lean, Mathlib, and a live generation
python3 corpus/mathdata.py
```

`corpus/mathdata.py` compiles every gold proof in the core corpus and prints a
line per item. A clean run ends with `16/16 gold proofs compile`. That is the
first thing to check, because every later number assumes it: if a gold does
not compile, the corpus is broken rather than the model.

Then verify the whole branch:

```bash
python3 run_suites.py --heavy
```

## What a run shows

```bash
python3 prover/mathrepair.py --rounds 2 --candidates 2 --bytes 96 \
        --out research/results/mathA --latex
```

Three artifacts land in the output directory: `results.jsonl` (one record per
item per round, with the attempt text and Lean's diagnostics), `summary.json`
(the totals), and `report.tex`. Then:

```bash
pdflatex research/results/mathA/report.tex
```

The PDF is the deliverable: the statement, the gold proof, the model's attempt
and the compiler's complaint, per item. On the model in this repository the
attempts are blank, and the report says so per item rather than in aggregate.

The deterministic stages are the ones that close goals:

```bash
python3 prover/tactics.py --out research/results/tactics --latex
python3 research/bench_close.py --bench mathhard --backend both
```

## Run the suites

| Suite | What it proves |
|---|---|
| `model/core_test.py` | the seam loads both checkpoint generations and the gate is live |
| `model/sync_test.py` | every core module loads from the checkout `core.REBAR` resolved |
| `gates_test.py` | the oracle accepts a proof and refuses a placeholder, every gold compiles, the prompt shapes and the LaTeX layer hold |

`gates_test.py` needs Lean and, for the complex tier, the Mathlib project. It
takes about 25 seconds. Without Mathlib it still runs, and the complex items
report as unverified rather than as model failures.

## When something goes wrong

| Symptom | What it is |
|---|---|
| `/usr/bin/elan` exists but `lean` does not run | that `elan` is the ELAN annotation application, not Lean's toolchain manager. Install Lean's elan from `leanprover/elan`; the oracle then finds `~/.elan/bin/lean` |
| `lean toolchain not found (expected ...)` | the oracle's own message: no binary at that path and none on `PATH`. Set `LEAN` to a working binary |
| The complex tier reports every item unverified | no Mathlib project, or `--project` points at one with a different toolchain. The project must be on `v4.37.0-rc2` |
| `lake` fails without a parsable diagnostic | two processes sharing one lake workspace. The oracle retries once and then prefers the project's `.leanpath` cache, which bypasses lake entirely |
| Every corpus gold compiles but the loop compiles nothing | that is the branch's measured result, not a broken install. `docs/MODEL.md` explains why |
| No PDF after `--latex` | `pdflatex` is missing; `report.tex` is still written and can be compiled anywhere |
| `model checkpoint missing` | the weights are committed; `git checkout -- models` restores them, and `python3 prover/setup.py` says what else is missing |
| `no usable base checkout` | the `vendor/rebar` submodule is empty: `git submodule update --init --recursive` |
| `ModuleNotFoundError: torch` | `python3 prover/setup.py --venv` builds a private interpreter with a CPU torch in `.venv` |

## From a harness

`prover/server.py` serves the same machinery over MCP on stdio, which is how a
dsh session uses it: `math_ask`, `math_status`, `math_check`, `math_ladder`,
`math_prove`. `prover/serve` starts it with the checkout's own interpreter.

`math_ask` takes a question in words, reads it as a Lean statement, and checks
the statement it read. Use it when the request is informal:

    math_ask: is n times 1 still n?

It answers with the reading it chose, so a wrong reading is visible as a
statement rather than hidden in a verdict. It refuses a sentence it cannot
read and names the words it did not know.

## Remove it

The repository is self contained in its own directory. Lean lives in `~/.elan`,
Mathlib in its own checkout, an interpreter built by `--venv` in `.venv`, and
the corpora are code, so removing the checkout removes the branch. Nothing was
installed system wide. A copy installed for a harness lives at
`~/.local/share/rebar-math`, which is the only path outside the checkout.
