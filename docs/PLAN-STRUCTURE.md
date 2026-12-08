# The structure plan: one step at a time, with the compiler as the decomposer

Written 08/12/26, after three measurements that each closed a door.

## What the measurements already say

| Arm | Result | What it rules out |
|---|---|---|
| `prover/rungpick.py` (09/12/26, `9e7b1dc`) | model 294/320 at 1.06 calls, ladder 301/320 at 1.04; residue 1 of 8 | choosing a *whole tactic* better. `simp` alone closes 92% of a one-word-proof corpus, so there is nothing to rank |
| residue reading (`a6e32b4`) | 4 of 8 solvable residue items are plain `grind`; 4 need a name | that the residue is a naming problem alone |
| `prover/premiserank.py` (08/12/26, `a79d1d4`) | gold name at median rank 121, recall@5 25%; **perfect names close 7 of 32** goals bare `simp` cannot | premise ranking as the next lever. Retrieval is 2 declarations behind perfect names, and perfect names are not enough |

The common cause is the same in all three: **the unit of generation is a whole proof, expressed as one tactic.** A one-word proof cannot be an induction. Every arm above measures how well that unit is chosen, and the answer is that the unit is wrong.

## What the successful systems actually do

Nine papers, one mechanism, and it is not prompting.

| Work | Unit | Mechanism | Reported |
|---|---|---|---|
| [GPT-f, 2009.03393](https://arxiv.org/abs/2009.03393) | one tactic | generate into the assistant's metavariables, search over resulting states | first LM prover; new short Metamath proofs |
| [COPRA, 2310.04353](https://arxiv.org/abs/2310.04353) | one tactic | propose → execute → read feedback → propose, stateful backtracking | beats ReProver on miniF2F with GPT-4, no finetuning |
| [InternLM2.5-StepProver, 2410.15700](https://arxiv.org/abs/2410.15700) | one tactic | tactic-by-tactic best-first search, critic model orders the frontier | 59.4% → 65.9% |
| [BFS-Prover, 2502.03438](https://arxiv.org/abs/2502.03438) | one tactic | best-first tree search, DPO on compiler error feedback, length normalisation | **72.95% miniF2F** |
| [DeepSeek-Prover-V2, 2504.21801](https://arxiv.org/abs/2504.21801) | subgoal | recursive proving pipeline: decompose, prove subgoals, assemble | SOTA open model |
| [Hilbert, 2509.22819](https://arxiv.org/abs/2509.22819) | subgoal | recursive decomposition; prover or reasoner per subgoal, verifier refines | **99.2% miniF2F, 462/660 PutnamBench** |
| [HTPS, 2205.11491](https://arxiv.org/abs/2205.11491) | state | MCTS over proof states, expert iteration | miniF2F 31% → 42% |
| [DSP, 2210.12283](https://arxiv.org/abs/2210.12283) | sketch | informal proof → formal sketch with intermediate claims → prover per subgoal | sketches follow informal steps |
| [Chain of States, 2512.10317](https://arxiv.org/abs/2512.10317) | state | extract formal *states*, then map states to tactics | states are the checkable intermediate |

Not one of them generates a proof as a single artefact, and not one of them *writes the decomposition*: they apply a step and read the subgoals the checker produces. Decomposition is not authored, it is observed.

That distinction is what makes this branch's situation different from its three failed arms. The compiler is already here, and it already decomposes.

## The mechanism, verified

A tactic macro that prints the goals after each step, compiled against Mathlib:

```lean
elab "GOALS" : tactic => do
  let gs ← getGoals
  let msgs ← gs.mapM fun g => ppGoal g
  for m in msgs do logInfo m!"STATE>>> {m} <<<STATE"
```

Applied to the odd-numbers problem, after `induction n with`:

```
STATE>>> case zero
⊢ ∑ k ∈ Finset.range 0, (2 * k + 1) = 0 ^ 2 <<<STATE
STATE>>> case succ
k : ℕ
ih : ∑ k ∈ Finset.range k, (2 * k + 1) = k ^ 2
⊢ ∑ k ∈ Finset.range (k + 1), (2 * k + 1) = (k + 1) ^ 2 <<<STATE
```

One compile, both subgoals, hypotheses included. The problem that motivated this plan is now a two-node tree: `simp` closes `zero`, `rw [Finset.sum_range_succ, ih]; ring` closes `succ`. Cost of the compile: 28.5 s, dominated by the Mathlib import — so a whole *frontier* of candidate steps shares one compile.

## Scope: what the current unit cannot reach

| | count |
|---|---|
| theorem/lemma declarations in Mathlib | 176,445 |
| with a multi-line proof (`:= by` then continuation) | 116,137 (66%) |
| `obtain` uses | 20,359 |
| `cases` uses | 5,234 |

The harness's unit is one tactic, which by construction addresses the single-line third. Everything above is currently out of reach, not for want of a better ranker, but because the unit cannot express a second step.

## The plan

Four phases, each with a definition of done and a fallback. Phases A and B need no training and answer the question "does structure pay, with the model we have".

### Phase A — step executor (90 min)

`prover/steprun.py`: given frontier nodes and candidate steps, emit one Lean file, compile once, return each node's child states plus which candidates closed.

- Step vocabulary is closed and each entry translates to text: `INDUCT <var>`, `CASES <var>`, `INTRO <names>`, `RW [<names>]`, `SIMP [<names>]`, `APPLY <name>`, `EXACT <name>`, `CONSTRUCTOR`, `REFINE <hole>`, `USE <term>`, `DONE`.
- `DONE` is the ladder: the existing ten rungs run *inside* the executor as the leaf policy. The ladder stops being the whole strategy and becomes the base case of the recursion.
- **Done when:** the odd-numbers declaration closes by a depth-2 search driven from Python, child states parsed, and the compile count reported per depth.
- **Fallback:** if state parsing is unstable, emit states as one line each (target only) and accept the loss.

### Phase B — search with the model as step ranker (2 h)

`prover/stepsearch.py`: best-first over states. Priority = the byte model's score for each candidate step, given `GOAL <state>\nSTEP `.

- Bench 1: the 320 held-out one-word declarations, to confirm nothing regresses against the ladder (301/320 at 1.04 calls).
- Bench 2: the 27-item `rungpick` residue, where the ladder needs 2.38 calls and the model needs 3.12.
- Bench 3: the structural set — declarations whose proofs are multi-line — which the ladder scores 0 on by construction.
- Report closure, nodes expanded, compiles, and deepest path.
- **Done when:** the odd-numbers item and at least 5 of the 27 residue items close, at a stated cost.
- **Stop condition:** if fewer than 3 of 27 close with the untrained model, the model is not ranking steps usefully. Then the search runs on heuristic ordering (vocabulary order, shortest-first, closers before openers) and the report says so.

### Phase C — state corpus and step model (3 h)

`corpus/proofsteps.py`: replay Mathlib proofs step by step through the same executor, recording `(state, step)` pairs, *including the subgoals Lean creates*, which is data the source files do not contain. Then `training/train_steps.py` trains the byte model on `GOAL <state>\nSTEP <step>`.

- Sample rather than sweep: one compile per declaration means Mathlib-scale replay is hours; 3–5 k declarations is enough for a first signal.
- **Done when:** held-out step accuracy beats the vocabulary-order baseline, and re-running Phase B's search with the trained model improves closure.

### Phase D — expert iteration (only if B or C shows signal)

Successful searches become training data; failures feed a preference pass on compiler errors, as BFS-Prover does. Two rounds, each with a measured delta. No new machinery.

## The one risk that can sink it

The core sees **128 bytes** of attention over a 1024-byte tile, with exact copy available across the prompt. A goal state with two hypotheses is 150–300 bytes. So:

- The model can *copy* a name from the prompt, but cannot reason across hypotheses it cannot attend to.
- Therefore the division of labour is: **the model picks the step type from the closed vocabulary; names and witnesses come from retrieval, bounded to the top 3 candidates.** That is consistent with the branch's doctrine — closed vocabulary in, translator out, compiler judges — and it means the model is a 12-way classifier over a 128-byte suffix, which is a fair ask at 3M parameters.

If that still fails, the honest conclusion is that this core cannot rank structural steps, and the search must be heuristic-only. That is a finding, not a defeat, and Phase B measures it either way.

## How we will know it worked

| baseline | closure | calls |
|---|---|---|
| ladder only | 301/320 | 1.04 |
| ladder + one-word model | 301/320 | 1.06 |
| **search with structure** | ? | ? |

The only claim worth making at the end is: *on declarations the ladder cannot close at any depth of one tactic, search with decomposition closes N of them, at C compiles per problem.*
