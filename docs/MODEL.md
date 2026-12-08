# The model

What this branch runs, what it can prove, and where it stops.

## What it is

Two things sit side by side here, and the difference matters.

| | |
|---|---|
| The network | `Rebar7`: the base byte model with the copy gate folded in, 3.1M parameters, one checkpoint at `/data/ornith-byte/rebar8_v7.pt` |
| Vocabulary | 260 symbols: bytes 0 to 255, plus BOS, EOS, EOT and PAD |
| Decode | `core.decode`: greedy or top-k continuation, streaming copy index carried across steps, no KV cache |
| The judge | Lean 4.36 through elan, or a Mathlib project on toolchain `v4.37.0-rc2` |
| The stages | a symbolic ladder, retrieved-name templates, and library search |

The network writes bytes. Lean says whether those bytes are a proof. Everything
that is actually good at mathematics in this repository is the second thing:
an ordered ladder of generic tactics and a search stage that runs only after
the ladder fails. Neither one asks the network anything.

## What it does, and what it refuses to do

The network continues a prompt: a comment line, a theorem statement, then the
`:=` where a proof goes. It emits a few hundred bytes. Those bytes, prepended
by the statement and checked by the oracle, either compile or do not.

What it refuses is the useful part, and the refusal is real rather than
stylistic:

| Refusal | How it is enforced |
|---|---|
| A placeholder is not a proof | `sorry` and `admit` only warn in Lean, so the oracle rejects any source containing them |
| A blank completion is not a proof | an empty body leaves the statement unterminated, which is a parse error |
| A timeout is not a proof | the oracle returns not ok with the elapsed seconds |
| A generated identifier is not a name | nothing is imported into a candidate unless it exists in the base or the retrieved set |

## What each stage can close

Measured on the 14 goal hard bench and the 47 verified pairs, with Mathlib
imported:

| Stage | Hard bench, 14 goals | Verified pairs, 47 |
|---|---|---|
| Symbolic ladder | 6 | 41 |
| Retrieved-name templates | 0 | 3 |
| Library search (`apply?`, `gcongr`, `nlinarith`) | 5 | 3 |
| The byte model | 0 | 0 |
| **Total** | **11** | **47** |

The model stage contributes nothing, and the reason is mechanical. A repair
round needs the diagnostics to contain something worth copying. The attempt
arrives blank or Python shaped, the diagnostics describe an unterminated
theorem, and the next round copies the diagnostics rather than a proof. 56
attempts on the hard bench produced 0 compilations and 0 improvements.

## Limits, stated plainly

- The network has never seen Lean. Its training corpus is code and documents,
  so `by omega` is not in its distribution, and 81 attempts show it.
- No training happens here. Every number is one fixed checkpoint.
- The ladder covers core Lean: `rfl`, `decide`, `simp`, `omega`,
  `norm_num`, `positivity`, `ring`, `nlinarith`, `tauto`, `aesop`, `grind`,
  `simp_all` and a conjunction splitter. It does not know a lemma by name.
- The reals need Mathlib. Without a Mathlib checkout the complex tier cannot
  be stated, let alone proved.
- Two goal families stay open by design of their gold: `Tendsto` needs two
  plies because `continuity` delegates to `aesop` with no real-limit rules,
  and one goal needs `exact?` to reach a lemma it does not reach inside
  200,000 heartbeats.
- A retrieved name is a guess. Embedding similarity got 3 of 47 and none of
  the hard 14; `apply?` unifies against the goal and does better.

## What it would take

The pipeline is finished and waiting for a model that has seen proofs. What
would change the answer, in order of how much it would buy:

| Change | Why it is the lever |
|---|---|
| Supervised fine tuning on Lean proofs | the prompt shape, the oracle and the repair loop already exist; only the distribution is wrong |
| A two-ply macro for `Tendsto` | closes h01 and h02 without a bigger retriever |
| Goal spelling normalised to the library's | closes h11, where `exact?` cannot match a goal printed two ways |
| Larger reach, not a larger index | the codegen branch measured reach as the binding constraint; nothing here contradicts it |

None of those is a bigger index or a smarter prompt. The corpus and the oracle
are already the part that works.

## Load it yourself

```python
import sys
sys.path.insert(0, "model")
sys.path.insert(0, "prover")

import torch
from core import decode, load_model
from leancheck import compile_lean

model, _ = load_model()                     # rebar8_v7.pt, base plus gate
prompt = "theorem add_zero (n : Nat) : n + 0 = n :=\n"
ids = torch.tensor(list(prompt.encode("utf-8")), dtype=torch.long)
gen, hits = decode(model, ids, n=120)
attempt = bytes(b for b in gen if b < 256).decode("utf-8", "replace")

src = "theorem add_zero (n : Nat) : n + 0 = n := %s\n" % attempt
print(compile_lean(src)["ok"])              # False: the model writes nothing useful

print(compile_lean("theorem t : 2 + 2 = 4 := rfl\n")["ok"])   # True
print(compile_lean("theorem t : 2 + 2 = 4 := by sorry\n")["ok"])  # False
```

`decode` returns `(generated, hits)`, where `hits` counts prediction positions
that the copy gate served from the prompt or from earlier output. `compile_lean`
returns `ok`, `errors`, `warnings`, `exit`, `raw` and `seconds`, and never
raises on a Lean error.

## Where the numbers come from

Every table in the README and in `docs/MEASUREMENTS.md` traces to a JSON file
in `research/results/`, produced by a script in `prover/` or `research/`. The
stages report their own attribution: `bench_close_hard_search.json` and
`bench_close_search.json` record how many goals each stage closed, so a claim
about which stage did the work can be re-read rather than trusted.

## Provenance

- Lean 4.36, installed through elan into `~/.elan`. The host's `/usr/bin/elan`
  is the ELAN annotation application, a name collision, so the oracle resolves
  the binary by path and accepts a `LEAN` override.
- Mathlib in `/home/eclipse/mathlib4`, toolchain `v4.37.0-rc2`, with a
  `.leanpath` cache the oracle prefers over `lake env lean` for speed and
  stability when two processes share the workspace.
- TeX Live for the PDFs. The reports are `report.tex` under
  `research/results/`, compiled with `pdflatex`.
- The model is the base's `v7.py` through `vendor/rebar`, so the weights and
  the decode path are the base's, not a fork of them.
