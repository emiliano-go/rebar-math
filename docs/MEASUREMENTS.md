# Measurements

The dated record behind the README. Each section is one measurement, in the
order it was taken, on the corpus and date named in its heading. Every run's
JSON is in [`research/results/`](../research/results/).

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
failure is the model's, not the harness's. `research/results/math{A,B,C,D}/report.tex`
and the compiled PDFs carry every attempt with its Lean diagnostics.

## Options B and C (07/12/26)

Two answers to "then feed it something better", measured on the same 16 core
statements unless noted.

**C - a symbolic tactic ladder (`prover/tactics.py`).** A fixed, ordered ladder of
generic tactics, one oracle call per rung, first close wins, no model at all.

| ladder | statements | closed | per item | miss |
|---|---|---|---|---|
| corpus preludes as authored (13 rungs) | 28 | 27 (96.4%) | 3.2 s | the derivative |
| Mathlib imported everywhere (13 rungs, goal renamed) | 28 | 27 (96.4%) | 9.0 s | the derivative |

Wins by rung without `--mathlib-all`: `rfl` 8, `omega` 7, `simp` 4, `decide`
3, `grind` 2, `ring`, `positivity`, `norm_num` 1 each - `grind` is in this
core Lean and closes the two propositional items there. With Mathlib
imported everywhere `tauto` takes those two instead, and the goal has to be
renamed `rebar_check` because Mathlib already declares `add_zero` (without
the rename every rung fails on the name clash). The corpus is solvable by
search - a zero from the model is a property of the model, not of the task.
The one statement search does not close is the derivative, which needs the
specific lemma (`hasDerivAt_pow`) rather than any generic rung.

**B - an open book of proofs (`prover/openbook.py`).** The same `ByteIndex`, the
same gate, prefilled from a corpus of proven Lean, with a tight prompt that
ends on `:=` so the boundary can meet a page.

| keys | gate | stop at decl | book | passed |
|---|---|---|---|---|
| 8 | trained (g = 0.43) | no | golds | 0/16 (635 copy hits) |
| 8 | pinned 0.9 | no | golds | 0/16 |
| 8 | pinned 0.9 | no | none | 0/16 |
| 16 | trained | no | golds | 0/16 |
| 16 | pinned 0.9 | no | golds | 0/16 |
| 16 | trained | yes | golds | 0/16 |
| none | trained | no | none | 0/16 |
| 16 | pinned 0.9 | **yes** | golds | **13/16** |

Four layers, each measured separately:

* reachability - statement tails that meet a page: gold book 28/28, a 3.3 MB
  Mathlib book **3/28 at 8-gram keys and 0/28 at 16**;
* fidelity - clean walks of a page the book certainly holds: **10/28 with
  8-gram keys, 25/28 with 16**, which is exactly the ambiguity `pack_keys`
  documents (`key_order=16` is its fix);
* calibration - at the boundary the book answers the right byte (hit=1,
  `' '`, `base_p = 0.003`, base top `0.84`) and the trained gate returns
  `g = 0.432`. The mix gives the retrieved byte `g` and scales the rest by
  `1-g`, so the copy wins only when `g > 0.456` - it misses by 0.024;
* structure - even with a right byte, right keys and a pinned gate the copy
  walks past the proof into the next theorem (`:= rfl` followed by
  `theorem components_sum : ...`), and the file dies on the truncated
  declaration. Cutting at the next declaration keyword is what makes the
  13/16 cell compile.

So B reproduces a page that is in the book, and nothing else. Its ceiling is
the book's coverage, which for a real Mathlib corpus at specific keys is
zero. `research/results/math{F..M}/report.tex` carry the attempts; `tactics_mathlib/`
and `tactics/` carry both ladders.

## The hybrid: ladder, then a retrieved premise in a template (07/12/26)

C and B combined, with one codegen instinct kept: never compose text, substitute
into a template. `prover/premise.py` indexes **176,459 theorem and lemma declarations**
from Mathlib's 8,755 source files (namespace-qualified, statement text only -
the lemma's own name is not a feature) in 4.6 s and scores a goal against them by
idf-weighted token overlap. Three tokenizer decisions were made by measurement,
not taste: numerals are dropped (a rare literal outranks the family lemma),
unicode type sigils are normalised (`ℝ` meets `Real`, `√` meets `sqrt`), and
single-letter binders are **kept** - dropping them looked right and measured
worse on a controlled rebuild (recall@5 2/8 -> 0/8, @10 3/8 -> 1/8).

Retrieval quality on its own, against known gold lemma names:

| scoring | recall@1 | @3 | @5 | @10 |
|---|---|---|---|---|
| cosine | 0/8 | 0/8 | 2/8 | 3/8 |
| coverage-normalised | 0/8 | 0/8 | 0/8 | 0/8 |

The misses are structural rather than accidental: for "the derivative of sine",
the composition rule `HasDerivAt.sin` shares the goal's entire vocabulary and
outranks the lemma that applies, `Real.hasDerivAt_sin`.

`corpus/mathlemma.py` is the tier this is measured on: eight statements whose proof is
a single named lemma away, every gold verified before use (two golds were wrong
on first writing and the oracle caught them). `prover/hybrid.py` runs the ladder, then
substitutes each retrieved name into `exact L`, `exact L _`, `exact L _ _`,
`simpa using L _`, `simp [L]`, `rw [L]`; where retrieval fails it re-runs with
the gold name, which bounds what the templates can express.

| configuration | items | closed | how |
|---|---|---|---|
| ladder alone | 8 | 2 | `decide` (Prime 2), `positivity` (x^2 >= 0) |
| + retrieved premise, top 3 | 8 | +0 | retrieval offered no usable name |
| + retrieved premise, top 5, corrected tokenizer | 5 | +1 | `exact hasDerivAt_id' _` |
| + gold name (template ceiling) | 8 | +5 | every one closed with `exact L _` |
| still open | 8 | 1 | `lem_pow` needs a three-step proof, not one application |

So the plumbing is sound and premise retrieval is the binding constraint - the
literature's "key bottleneck" claim, measured locally. Note the `lem_id` cell:
the gold `hasDerivAt_id` was absent from the top five, but `hasDerivAt_id'` was
there and proves the same goal, so recall@k of the *gold* name understates what
retrieval is worth. Cost: a ladder sweep is 13 oracle calls (~33 s) on an item no
rung closes; a template close is one or two (~5 s).

Which codegen tricks transferred: **verify-or-drop** (two tier golds failed and
were fixed before any measurement), **template plus rename** (the rung and the
lemma name - the workhorse, five closes), and the **ledger** (every compile
recorded, every stage labelled, a retrieved close flagged when the gold name was
never offered). Which did not: **copy-and-rename of source** - a proof is not a
file with renamable identifiers, and the tactic template already is the rename,
so the suffix table has nothing to add once the name is known.

## The encoder: premise selection with a dense scorer (07/12/26)

The hybrid's ceiling was retrieval, so the scorer was replaced and nothing else:
`prover/premise_emb.py` keeps the same 176,459-declaration index and the same
`load/retrieve` interface, and embeds each signature instead of counting tokens.
Two backends, both cached locally - `all-MiniLM-L6-v2` (22.7 M parameters, 384
dimensions) and `potion-retrieval-32M` (a 32 M static retrieval model, 512
dimensions, via `model2vec`). The name is still not a feature: only the
statement text is embedded, so the recall numbers stay comparable.

Throughput measured under the machine's real load (average 36 on 16 cores, so
absolutely not a clean benchmark): MiniLM 88 short texts/s at 8 threads (65 at
4 and at 16 - more threads oversubscribe), i.e. about 33 minutes for the whole
index, which was stopped at 16,384 (9 %); the static model encodes the same
176,459 signatures in **1.3 s**. So the encoder question is also a cost
decision, and the static retriever is the one measured end to end.

Recall@k of the gold lemma against the 176k-name pool, same eight statements,
same scoring code - **these eight were too few, and the 47-pair bench below
supersedes the numbers: the encoder's @5 is 6/47, not 3/8, and the lexical
scorer's is 3/47.**

| retriever | @1 | @3 | @5 | @10 |
|---|---|---|---|---|
| idf token overlap (`prover/premise.py`) | 0/8 | 0/8 | 2/8 | 3/8 |
| static encoder, whole signature | **2/8** | **3/8** | **3/8** | **3/8** |
| static encoder, conclusion only | 0/8 | 0/8 | 0/8 | 1/8 |
| RRF fusion of encoder and tokens | 1/8 | 2/8 | 2/8 | 3/8 |

What the encoder fixes is exactly what vocabulary lost: `Real.hasDerivAt_sin`
and `Real.hasDerivAt_exp` are rank 1-2, because "the derivative of sine" and
`HasDerivAt sin (cos x) x` share meaning, not spelling (`Complex.hasDerivAt_sin`
- a different type - is what token overlap kept choosing). What it does not fix
is family confusion: `hasDerivAt_pow` and `Nat.prime_two` still lose to
near-duplicate relatives, and a static average cannot tell a generic instance
from its special case. The ablations were affordable because the static index
costs 1.3 s: my hypothesis that the conclusion alone would match better measured
**0/8 at top 5**, so the binder context stays. One bookkeeping bug was worth
finding: the item statement carries `theorem lem_sin`, and those two words
pushed the right lemma out of the top six; stripping the declaration header (as
the lexical scorer already did with its stop words) restored rank 1 for all four
derivative and sqrt items.

The closed count, on the five items whose proof is one lemma away:

| stage-2 names | closed by retrieval |
|---|---|
| lexical top-3 | 0/5 |
| lexical top-5 | 1/5 (a variant, `hasDerivAt_id'`) |
| encoder top-5 | **4/5** |

`research/results/hybrid_emb.json`: five items, five solved, four closed by a retrieved name
(`by exact Real.hasDerivAt_sin _`, and the same shape for cos, exp, sqrt), one
by the oracle (`lem_id`), 123 compiles, 263 s, gold-name recall 4/5. That is the
claim the measurement was built to test: with a semantic retriever the pipeline's
closed count is a function of the **encoder**, not of the template inventory -
the templates were unchanged and closed four of five once the names arrived.

## The honest denominator: 47 verified pairs (07/12/26)

The 8-statement eval was too small, and widening it corrected the read.
`corpus/mathbench.py` is 47 goals - Nat, Int, List, Set, Function, real analysis,
Finset - each one lemma away from closure, each gold proof compiled against
Mathlib before it counts (47/47 verified; the first pass dropped 7, and the
proofs were fixed until they compiled, not until they looked right). Theorem
names are neutral (`b07`, not `b_nat_mul_comm`) so a name cannot leak the
answer into the query.

| retriever | @1 | @3 | @5 | @10 | @5 95% CI |
|---|---|---|---|---|---|
| lexical, gold name | 1/47 | 3/47 | 3/47 | 4/47 | 2-17% |
| lexical, same lemma any namespace | 2/47 | 5/47 | 5/47 | 6/47 | 5-23% |
| static encoder, gold name | 3/47 | 6/47 | 6/47 | 8/47 | 6-25% |
| static encoder, same lemma any namespace | 4/47 | 8/47 | **9/47** | 10/47 | 10-33% |

The encoder is worth roughly twice the lexical scorer, and @5 is 13% (gold) or
19% (family) - not the 38% the 8-statement set suggested. Both are weak exactly
where the goal is a generic algebra identity (encoder: nat 0/15, int 0/4,
list 0/8) and strongest on real analysis (5/12), which is the family the
5-item tier was built from. The earlier "4/5 closed" result is real and is not
representative.

Two causes, both structural:

- **the pool is polluted.** For `n * 1 = n` the encoder returned
  `Rat.natCast_div_self` and `Cardinal.continuum_add_nat`; for
  `a + b + c = a + (b + c)` it put `Mathlib.Tactic.Algebra.add_assoc_rev`
  above `Nat.add_assoc`. Dropping `Mathlib.Tactic.`/`.Meta.`/`.Lean.`/`.Util.`
  from the candidate list (as the numbers above do) is worth 1-3 items.
- **a generic lemma answers a concrete goal.** `mul_one` proves `n * 1 = n` as
  well as `Nat.mul_one`, and `hasDerivAt_id'` closed `lem_id` when
  `hasDerivAt_id` was outside the top ten. The gold-name column under-counts
  what the loop can use; the family column is a proxy for that, and only a
  compile confirms it - which is why the hybrid's real metric stays the closed
  count, not the rank.

The implication for the loop: at @10 of 10/47 the hybrid needs a handful of
candidate names per item and the compile ledger to keep only what closes -
about one item in five, against the templates' 4/5 on the derivative tier. So
the next measurement should score per family rather than pooled: a retriever
that is 40% on analysis and 0% on `Nat` should be deployed where it is 40%.

## Does the premise close? The 47 pairs, compiled (07/12/26)

`bench_close.py` answers what `retrieval_bench.py` can only approximate, because
a rank is not a proof. One Lean file per item: the verified gold proof first as a
control, then the eight ladder rungs, then each retrieved name in the pipeline's
own six template forms. One compile per item - a failing `example` does not abort
the file - and every diagnostic is mapped back to the line that produced it, so
each attempt is scored by the declaration it sits on. The control is what makes
that sound: an item whose gold proof does not come back clean is recorded unknown
rather than counted either way. It did not happen here - 0 unknown of 47 in both
cells.

| stage | lexical | encoder |
|---|---|---|
| closed | 38/47 | **41/47** |
| ladder alone | 37/47 | 37/47 |
| closed by a retrieved name | 1/47 | 4/47 |
| marginal (ladder could not, retrieval did) | 1 | **4** |

The headline misleads alone, because **the ladder closes 37 of 47**: every `nat`,
`int`, `list` and `finset` goal here is one `omega`, `ring` or `simp` away, so
retrieval has nothing to add where the goal is a computable identity. The
denominator that means something is the ten items the ladder cannot close, seven
of which are the analysis family:

| family | ladder-open | closed by encoder |
|---|---|---|
| real | 7 | 4 |
| set | 2 | 0 |
| function | 1 | 0 |

On goals that actually need a premise the encoder closes **4 of 10 (40%)** and
lexical closes **1 of 10**, and all four are derivatives (`Real.hasDerivAt_sin`,
`_cos`, `_exp`, `Real.sqrt_sq_eq_abs`) taken with `exact L _`. Exactly one
template form ever wins; `rw [L]`, `simp [L]` and `simpa using L _` closed
nothing here. The open set and function items are retrieval misses rather than
template failures: `b28` is `s ∩ t = t ∩ s`, where the gold `Set.inter_comm`
never reached the top five.

A note on the rung inventory: the first version of this file duplicated five
forms by hand and left out `rw [L]`, which the pipeline has. That would have
under-counted silently, so the list is imported from `hybrid.STAGE2_RUNGS` now
and a suite gate fails if a rewrite form disappears again. Re-measuring with it
changed no close - the missing rung was a correctness bug, not a lost item.

Two measurements now agree: the encoder is the better scorer (three marginal
closes to one after the scoring fix below) and its usefulness is family-shaped,
not uniform. The loop should not ask it for `Nat` identities.

## Coverage, the scoring fix, and the complex bench (07/12/26)

Three defects, each found by measuring rather than by reading:

- **The index never held whole families.** `List.length_append` and ten other
  gold lemmas were reported as retrieval misses when they had not been indexed
  at all. The extractor matched `^theorem`/`^lemma`, so every declaration
  written `@[simp, grind =] theorem length_append ...` was invisible - a large
  share of both Mathlib and core. Allowing attribute blocks and modifiers, and
  adding the toolchain's `src/lean` root (core, where the list algebra lives),
  takes the index from 176,459 to **239,004** declarations and the bench's
  uncovered gold names from 11 to 4.
- **The pool message was a literal.** `retrieval_bench` printed "pool 176,459
  declarations" from the format string while querying whatever index was
  loaded. It reports the loaded size now.
- **Attempts were scored by their first line.** `bench_close` marked only the
  opening line of each attempt, so a multi-line proof that failed on its second
  tactic line looked clean. That reported the hard bench's `Tendsto` goals as
  closed by `decide`, which cannot close them. Each attempt owns a line span
  now; one of the encoder's four marginal closes on the 47 was that artefact.

Recall after the fix (47 pairs, gold name and same-lemma-any-namespace):

| retriever | @1 | @3 | @5 | @10 | @5 95% CI |
|---|---|---|---|---|---|
| lexical, gold | 1/47 | 4/47 | 5/47 | 7/47 | 4.6-22.6% |
| lexical, family | 2/47 | 8/47 | 9/47 | 11/47 | 10.4-32.5% |
| encoder, gold | 5/47 | 7/47 | 7/47 | 10/47 | 7.4-27.7% |
| encoder, family | 6/47 | 10/47 | **13/47** | 16/47 | 16.9-41.8% |
| union, family | | | **19/47** | | |

Encoder family@5 is 13/47 (28%) and the union of both retrievers is 19/47 (40%);
by family it is finset 2/2, function 1/1, real 5/12, list 2/8, nat 2/15, set
1/5, int 0/4. Closure on the same 47: lexical 38 (ladder 37 + 1), encoder 40
(ladder 37 + 3), union 41.

### The complex bench

`corpus/mathhard.py` is fourteen goals from the same books that need a script - a
continuity argument for a limit, a chain rule, an induction, an integral - each
verified before it counts, with several candidate proofs per item so the oracle
picks the one that compiles (14/14).

| stage | closed |
|---|---|
| ladder alone | 5/14 |
| plus encoder-retrieved names | 5/14 |
| plus lexical-retrieved names | 5/14 |

The ladder takes h05, h06, h14 (`decide`), h07, h12 (`simp`). Nine stay open:
both limit goals that need `Continuous.tendsto` plus arithmetic, the chain rule,
the polynomial derivative, the witness construction (`∃ x, x ^ 2 = 4`), the two
inequalities, and the induction.

**Retrieval adds nothing here.** Six template forms can apply one name, and none
of these goals is one application away. h08 is a template gap rather than a
mathematics gap - no rung constructs a witness - and that is the shape of what
is missing: the ingredient is a *script*, not a premise. Writing one is the
model's job, and this model does not write Lean at all.

## The ladder was also a copy (07/12/26)

The premise forms were a hand-copied inventory; so was the ladder. `bench_close`
carried eight tactics while `tactics.LADDER` has thirteen, and the five it left
out (`nlinarith`, `tauto`, `aesop`, `grind`, `simp_all`) closed four bench items
on their own. Both inventories now come from `tactics`, and a suite gate fails
if the bench's ladder is shorter than the pipeline's.

The "witness gap" named as a next action was not a template gap.
`exact ⟨_, by norm_num⟩` does not work: the hole is a metavariable, `norm_num`
cannot invent a value, and Lean answers "unsolved goals" - measured, not
assumed. What closes `∃ x, x² = 4` is a witness: `use 2 <;> norm_num`. So
witness handling is enumeration over small numerals, four rungs at one compile
each, gated on the goal containing `∃` so a non-existential goal pays nothing.
It is search, not reasoning, and it would miss a goal whose witness is not a
small numeral.

Re-measured with the pipeline's own ladder:

| bench | ladder | lexical | encoder | union | ladder-open |
|---|---|---|---|---|---|
| 47 simple pairs | 41/47 | 42/47 | **44/47** | 45/47 | 6 |
| 14 script goals | 6/14 | 6/14 | 6/14 | 6/14 | 8 |

This supersedes the counts above. The ladder is stronger than the copy said, so
the goals that need a premise are six rather than ten: the encoder closes
**3 of 6 (50%)** and lexical **1 of 6**. Per family on the 47, the encoder takes
real analysis 9/12 (6 ladder + 3 retrieved); every other family closes at the
ladder. On the 14 script goals retrieval closes **none of the eight** the ladder
cannot reach - those need a proof written, and no single application writes one.

### Depth, or expressiveness? (07/12/26)

Three experiments split the blame for those eight.

Deeper retrieval changes nothing: `bench_close.py --bench mathhard --top 10`
returns the same 6/14 (ladder 6, retrieved 0, marginal 0), so depth is not the
mechanism.

An oracle retriever does move it. Handing each open goal its **gold** lemma as
the only candidate, through the forms, separates the failures that look alike:

| verdict | goals | who is at fault |
|---|---|---|
| closes on a plain `exact` application | h11 | retrieval: the name ranks outside the top 200 |
| closes only once the inventory gained refine-with-assumption | h10 | the inventory, then retrieval: also outside the top 200 |
| no form closes it even with the gold name | h01, h02, h03, h04, h09, h13 | nothing but a script |

The middle row is the one worth naming, because it first read as an arity
ceiling and was not. `pow_le_pow_left₀` takes the two local hypotheses as
arguments: `exact pow_le_pow_left₀ _ _ _` fails with "don't know how to
synthesize placeholder for argument `hab`", every shorter arity fails on
"typeclass instance problem is stuck", and only `exact pow_le_pow_left₀ hx h 3`
compiles - which names the hypotheses, so no `exact` form can generalise. What
generalises is leaving the premises as holes and filling them from the context:
`refine pow_le_pow_left₀ ?_ ?_ _ <;> assumption` closes it, with the last
argument left for the goal to fix. Three such forms are in `STAGE2_RUNGS` now.

Re-measured with nine forms, nothing inflates: the 47 stay at 42/47 lexical and
44/47 encoder, and the hard bench stays 6/14. That is the honest shape of it -
the inventory was a real gap, closing it moved no measured number, because both
goals that a single application can now close need a name that neither retriever
surfaces (h11 and h10 both rank outside the top 200). So the ceiling here is
**8/14 (57%)**: 6 at the ladder plus those 2, and the remaining six need a proof
term built out of the local context - the model's job.

### Four probes on the two closable goals (07/12/26)

h10 and h11 are the only complex-bench goals a single application can close, and
neither retriever surfaces their lemma. Four probes, each run rather than
reasoned about:

| probe | h10 `pow_le_pow_left₀` | h11 `tendsto_one_div_add_atTop_nhds_zero_nat` |
|---|---|---|
| a deeper candidate list (`--top 10`) | still open | still open |
| query respelled in ASCII words | > 200 | > 200 |
| spelling unified (`𝕜`→`ℝ`, `𝓝`→`nhds`, `Filter.` dropped) | > 3000 | **615 → 330** |
| signature cleaned of its proof body | > 5000 | 619 → 615 |

Depth is not the mechanism. Notation is not the mechanism. Two hypotheses that
looked likely, and both died on contact.

The cleaning probe did find a real defect on the way. A signature ended at
`:=`, and an equation-compiler body has none, so `pow_le_pow_left₀` was indexed
as

    [PosMulMono M₀] [MulPosMono M₀] (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n, a ^ n ≤ b ^ n
      | 0 => by simp | 1 => by simpa using hab | n + 2 => by simpa only [pow_succ'] ...

- a signature whose vector was mostly `by simp`. Ending it at the first match arm
fixes that (12,752 of 239,004 signatures still carry a body, mostly `fun` terms
inside types, which belong there). Re-embedding the cleaned index moved that
rank by four places and changed nothing measured: closure stays 42/47 lexical,
44/47 encoder, 45/47 union, the complex bench stays 6/14, union recall@5 stays
19/47.

The signatures were not what was wrong, and the two failures differ:

- h11's signature is clean and says what the goal says, in another spelling -
  `{𝕜 : Type*}` with four typeclass binders against a monomorphic goal over `ℝ`.
  Unifying the spelling halves its rank, 615 → 330, which is still nowhere near
  a top five that already holds the NNRat twin of the lemma.
- h10's signature is schematic (`∀ n, a ^ n ≤ b ^ n`) where the goal is an
  instance (`x ^ 3 ≤ y ^ 3`). No respelling touches it: the encoder is being
  asked to see an instantiation, and a token-vector model cannot.

So 8/14 is an oracle ceiling and not a reachable one - reaching either goal
means ranking past 330 (h11) or 5000 (h10), and six forms over 330 names is 1,980
compiles for one goal. What the remaining eight need is a writer, not a
retriever.

## The model stage closes nothing (07/12/26)

`mathrepair.py --corpus hard` runs the branch's actual loop, statement in,
bytes out, Lean as the judge, diagnostics fed back, over the fourteen script
goals, with Mathlib imported:

| | value |
|---|---|
| attempts | 56 (14 goals × 2 rounds × 2 candidates) |
| closed | **0 / 14** |
| improved by a repair round | **0** |
| copy-gate hits | 2,692 |
| wall clock | 661 s, CPU |

So the full stack is **6 / 14**, not 8: the ladder closes six, and the model
adds none. Repair rounds change nothing because a repair needs the diagnostics
to contain something worth copying, and the attempts are blank or Python-shaped
before any feedback arrives, the same shape the first core-corpus smoke run
measured (0 of 3).

Two renderer defects surfaced with it, both caught by the oracle-free gate:
the report crashed on a corpus item with no `latex` field, and it transliterated
Lean (`⟨2, by norm_num⟩` became `<2, by norm_num>`), which misrepresents the
proof. Listings are now Unicode-faithful and typeset through lstlisting's
`literate` table; the document compiles with pdflatex (lualatex has no font
metrics on this host and xelatex has no format file), and a gate fails if a
corpus character is missing from the table: it caught `∘`.

### The library already searched (07/12/26)

The pipeline selects a premise by embedding similarity and then applies it
through six textual forms. Lean ships searchers that select premises by
unification against the goal instead, `exact?`, `apply?`, `gcongr`, `bound`, and the branch never called one. Measured one tactic at a time, one compile
each, on the eight hard goals the pipeline leaves open:

| goal | its gold proof | what closes it | time |
|---|---|---|---|
| h03 chain rule | 6 plies, `have`/`simpa` | `apply?` | 8 s |
| h04 `d/dx (3x³+2x)` | 8 plies, `have`/`simpa` | `apply?` | 8 s |
| h09 `0 ≤ x²+2x+1` | 1 ply with a hint term | `nlinarith [sq_nonneg (x + 1)]` | 2 s |
| h10 `x³ ≤ y³` | 1 ply | `gcongr`, `bound` (also `exact?` 7 s) | 2 s |
| h13 `Σ i = n(n-1)/2` | 7 plies, induction | `apply?` | 12 s |
| h11 `1/(n+1) → 0` | 1 ply | nothing, `exact?`/`apply?` exhaust 200k heartbeats |, |
| h01, h02 limits | 5 plies | nothing tried, `continuity`, `fun_prop`, `apply?` all fail |, |

Four of the eight fall to a single call. Nothing about h03, h04 or h13 needed a
script written: the library already holds the composed lemma, the chain-rule
instance, the derivative of a monomial, the closed form of the sum, and
`apply?` enumerates candidate conclusions with discrimination trees until one
unifies. Their gold proofs are 6, 8 and 7 plies of `have`/`simpa`/`induction`,
which is what *writing* that lemma costs, not what applying it costs.

That retracts the previous subsection's conclusion. "The other six need a proof
term composed from local hypotheses, the model's job" is measured wrong for
four of them: the embedding retriever ranked the lemma at 615 or past 5000
where `apply?` walks the environment and finds it.

Two measurement notes, because the first version of this probe lied. Running
twenty-five tactics in one file and attributing diagnostics by line reported
`exact?` and `apply?` closing all eight goals. A failed search can leave the
goal unsolved, and that diagnostic does not reliably land inside the attempt's
line range, so successes were invented. Every number above comes from a
one-tactic file; in that form `exact?` on h01, h02, h09 and h11 does not close, it exhausts 200,000 heartbeats.

What remains is small. h01 and h02 are `Tendsto` goals, where both `continuity`
and `fun_prop` fail because `continuity` delegates to `aesop` and no ℝ-limit
rules are registered for it; their gold is two plies, `have h : Continuous f :=
by continuity` then `simpa using h.tendsto a`. h11 needs its lemma by name and
`exact?` times out before reaching it. So the measured route to 13/14 is a
search rung placed *last* (2-12 s, paid only by goals the cheap rungs fail),
hint enumeration for `nlinarith`, and one continuity-to-`Tendsto` macro. None of
it needs the model.

### The search stage, measured (07/12/26)

The probe became a stage. `hybrid.stage3` runs only after the ladder and every
retrieved-name template have failed, cheapest rung first:

    gcongr, bound, apply?, exact?, then nlinarith with an enumerated hint

The hint grammar is built from the goal's own real variables - `sq_nonneg v`,
`sq_nonneg (v ± 1)` - because `nlinarith` can check a hint but cannot invent
one. `bench_close` runs the same inventory through `hybrid.search_rungs`, so
the bench and the pipeline cannot drift.

The hard bench, stage by stage:

| stage | goals | n |
|---|---|---|
| ladder | h05 `rfl`, h06 `decide`, h07 `simp`, h08 witness, h12 `simp`, h14 `rfl` | 6 |
| search | h03 `apply?`, h04 `apply?`, h09 `nlinarith [sq_nonneg (x + 1)]`, h10 `gcongr`, h13 `apply?` | 5 |
| open | h01, h02, h11 | 3 |

**6/14 → 11/14** for 292.9 s against 64.4 s - the search stage is paid only by
the goals the cheap stages fail, at 2-12 s each. The five it adds are the five
this branch had written off as needing a proof script: the chain rule, the
polynomial derivative, the inequality that needed a squared hint, the monomial
power inequality, and the seven-ply induction sum. `retrieved` is still 0, so
the conclusion is unchanged and now sharper: a name chosen by embedding
similarity closes nothing here, and Lean's own search closes five - because it
unifies against the goal instead of comparing 512 numbers.

The 47-pair bench moves the same way: 44/47 to **47/47**, the three it adds
(b34, b36, b41) all closed by `apply?`, at 586.5 s against 301.9 s. The search
stage does not only rescue hard goals - it closes the three items the encoder's
top five never contained.

What stays open is the honest remainder. h01 and h02 are `Tendsto` goals where
`continuity` delegates to `aesop` with no real-limit rules registered, and
their gold is two plies (`have h : Continuous f := by continuity` then
`simpa using h.tendsto a`). h11 needs its lemma by name and `exact?` does not
reach it inside 200,000 heartbeats. Both need a different lever - a two-ply
macro, and a goal printed in the library's own spelling - not a better
retriever.

## The corpus pass: Lean in, Lean out (08/12/26)

Every zero above was measured on a model that had never read Lean. The codegen
branch found that gap was worth more than any architectural change - 5.4005 to
0.6873 nats/byte once the weights saw code - so this pass asks the same
question with Lean as the corpus and the compiler as the judge.

**Corpus.** The toolchain ships its own sources (`Init`, `Std`, the `Lean`
compiler). [`corpus/leancorpus.py`](../corpus/leancorpus.py) writes them to
shards: 28.2 MB across 2591 files, held out by a stable hash of the path so 204
files are never trained on, cut at 1000 bytes so document boundaries stay
frequent. Core Lean, no Mathlib. The toolchain is picked by the compiler's own
`--version`, because the 4.37 sources open every file with `module`, which the
installed 4.36 rejects.

**Training.** [`training/train.py`](../training/train.py): one pass, 1800 steps
at 32 x 512 = 29.5 MB, 5e-4 warmup-and-cosine, 12.4 minutes at 0.41 s/step.

| | held-out Lean CE | bits/byte | parses | statements that parse | attempts with a Lean word |
|---|---|---|---|---|---|
| committed `rebar8_v7.pt` | 7.7890 | 11.23 | 3/48 | 3/16 | 0/48 |
| after one pass | 1.0814 | 1.56 | 13/48 | 11/16 | 20/48 |

7.7890 is worse than the uniform 5.545: the committed model does not merely
not know Lean, it actively mispredicts it. That is part of what every earlier
zero was measuring.

**What it writes.** [`prover/leanwrite.py`](../prover/leanwrite.py) grades an
attempt by where the compiler stops: a diagnostic from the parser's vocabulary
is `syntax`, everything the parser accepts and the elaborator refuses is
`elaboration` (3 candidates per statement, 160 bytes, first paragraph).

| class | before | after |
|---|---|---|
| empty | 16 | 5 |
| syntax | 29 | 30 |
| elaboration | 3 | 13 |

The contents changed more than the counts. Before, `elaboration` was junk that
happened to parse (`semiring.toBaseIO).intCast`); after, it is Lean: `match x
with | .size => return s`, `letI : Ord α :=`, `if h : i < n then some (←
get).toNat else none`. Continuing a held-out `Std.Data.DHashMap` file after
`@[simp] theorem runK_lift ... := rfl`, greedy then sampled:

```lean
@[simp]
theorem replaceExpr [TransCmp cmp] {f : α → β → γ} {k : α} :
    (t.filterMap f).fold (fun x h => f (f x (f x (f x
```

```lean
@[simp, grind =] theorem replaceMap_eq_singleton [TransCmp cmp] {k : α} :
    ∀ (a (total : Raw.WF) (t : Impl α β) :=
  ExtDT
```

The attributes, the class binder, the implicit arguments, the colon and the
body all sit where `Std` puts them, and the name is invented.

**What it still cannot do.** Six core statements, three rounds, two candidates
each, the same six that closed nothing before: **0 of 6, 36 attempts, 0
improved by repair**, 862 copy-gate hits. No proof compiles.

Reading: giving the model Lean does what giving it code did, one stage earlier.
Code moved it from noise to continuing files; Lean moves it from whitespace to
Lean declarations. Neither moves it to the task, because the task needs the goal
read and the corpus supplies only the dialect - and this corpus's dialect is the
compiler's own source, hash maps and `TransCmp`, not proofs. The next lever is
the register of the corpus (proofs, not compiler internals) and conditioning on
the goal, not more steps: 1.08 nats/byte says the language is learned, and the
zero survives it.

## The pseudocode pipeline: one word, translated (08/12/26)

Every model result in this document fails at the same place: the model writes
Lean and Lean rejects the syntax. `prover/leanwrite.py` measured it - before a
corpus pass, 0 of 48 attempts contained a Lean word at all.

The literature answers that by not asking for syntax. DSP (arXiv 2210.12283)
asks for an informal sketch and hands search to a prover; ReProver
(arXiv 2306.15626) retrieves premise *names* and substitutes them into
templates, and names premise selection, not generation, as the bottleneck;
NanoProof (arXiv 2610.11605) reports the useful unit of generation as a short
tactic. Chain of States (arXiv 2512.10317) goes further and asks for
intermediate proof *states* rather than tactics, because informal steps skip
what Lean needs spelled out.

This pass builds the smallest version: the model emits one word from a closed
vocabulary of ten rungs, and a translator emits the tactic.

**Corpus** (`corpus/rungpairs.py`): Mathlib's own proofs, 8755 files, cut to
each declaration's signature up to `:=` plus the head tactic of its proof,
canonicalised into the ten rungs. 23,920 declarations fell out; capped at 8000
per rung, because 91% of Mathlib's one-word proofs are `simp` and a corpus that
mirrors it teaches the model the word the ladder already tries first. Held out
by a stable hash of the path, so trained and measured declarations never share
a file. 11,774 declarations, 1.33 MB.

**Training** (`training/train.py`): 600 steps at 32x512, 5e-4 cosine, 9.8 MB
seen. Held-out CE **7.9898 -> 1.0551**.

**Translation** (`prover/rungpick.py`): the word becomes `by <tactic>`; the
declaration is renamed so it cannot collide with the Mathlib name, attributes
are stripped so a renamed copy cannot change what the next declaration's `simp`
sees, namespaces are restored, and the whole set compiles in one call with
per-declaration attribution by line number.

320 held-out declarations: 200 whose own proof is `simp`, 120 whose proof is
something else.

| | closed | Lean calls to close |
|---|---|---|
| fixed ladder, most frequent first (`simp`, `grind`, `rfl`, `aesop`, ...) | 301/320 | **1.04** |
| the model's one word, translated | 294/320 | 1.06 |
| the model, on the 27 the ladder needed more than one call for | 1 of 8 | 3.12 (ladder 2.38) |

The mechanical half is clean: **320 of 320 words were in the vocabulary**, so
not one attempt was a syntax error - the model cannot write syntax. That is the
entire failure class of every section above, deleted by construction.

The ranking half is not. The model learned two words, `SIMP` (77%) and `GRIND`
(23%), so its 92% hit rate is inherited from `simp`'s coverage rather than from
judgement, and on the residue - the only place a ranker can earn - it closes 1
of 8 and spends more calls than the fixed order.

What the corpus says matters more than what the model scored: **bare `simp`
closes 92% of held-out Mathlib declarations that were themselves proved by a
single word** (three of them recompiled in their own files to rule out batching
effects, 3/3). The search problem posed here is nearly degenerate - a fixed
order already costs 1.04 calls - so there is almost nothing for a ranker to
rank. That is a property of tactics without premises, not of this model.

Which is the retrieval literature's point exactly. The tactics left after
`simp` need *arguments* - a lemma name - and a name is not in the closed
vocabulary. The branch's own numbers say the same thing from the other side:
`hybrid.py` closes the lemma-application residue only when retrieval supplies
the right name, and `premise.py` is where the recall is lost. At this size the
measurable bottleneck is premise selection, and it is a ranking problem, which
is the one job this model has not yet been asked to do.


## What the residue actually needs (08/12/26)

The residue is the 27 of 320 held-out declarations that one rung does not close.
Eight of those are closed by some rung at all; the other 19 are closed by none
of the ten. Read the eight by what Mathlib's own proof supplies:

| proof head | count | the object it supplies |
|---|---|---|
| `by grind` | 4 | nothing - a rung the vocabulary already holds |
| `by simp [a, b]`, `simp only [..]`, `simpa [x] using h` | 3 | two names |
| `by aesop (add simp [..])` | 1 | a rule set |

So half of the solvable residue is a rung and half is a *name* that no rung can
supply. That is ReProver's premise-selection bottleneck measured on our own
residue instead of quoted: the model's word can be right and the goal still
stays open because `simp` needs to be told which lemma to use.

Two checks on that reading:

- **The 92%-by-`simp` figure is not an artifact of implicit binding.**
  Re-emitting the same 320 declarations under `set_option autoImplicit false` -
  which Mathlib sets in its own files and this harness does not - closes 294
  with `simp` against the 293 recorded under the ladder, so the laxer setting
  was not doing the work.
- **The eight cannot be replayed outside their files.** Their statements mention
  variables bound in the file's `variable` block, so re-emitted standalone they
  implicit-bind to a different goal and fail even when handed the right names.
  A premise experiment has to keep each declaration inside its file; that is a
  constraint on the harness, not on the idea.

## Premise ranking: the name is not the lever either (08/12/26)

The residue said half of what is left needs a lemma *name*. ReProver calls
premise selection the bottleneck, so the next step was to measure it on our own
corpus instead of quoting the claim. Two stages, one corpus, and the second
stage is the one that decides:

- [`corpus/premisepairs.py`](../corpus/premisepairs.py) - 33,434 declarations
  whose proof hands names to ``simp``, each with its goal, its names, its
  ``variable`` block and its namespace. 2,572 held out by file hash. 94% need
  the ``variable`` block: replayed without it the free names implicit-bind and
  Lean proves a different theorem.
- [`prover/premiserank.py`](../prover/premiserank.py) - coverage, the gold
  name's rank in the full retrieval order, and closure with the names swapped.

**Stage 1: can retrieval find the name at all?**

| | count | of |
| --- | --- | --- |
| declarations with a library name (not a hypothesis) | 117 | 120 |
| gold name present in the index | 85 | 117 |
| gold name ranked (score > 0) | 81 | 85 |
| median rank of the gold name | **121** | |
| recall@5 / @10 of ranked | **25%** / 31% | 81 |

So the name exists, and token-overlap retrieval buries it around rank 121. The
candidate set is reachable - 54% inside the top 200 - but the top-5 that a
``simp [...]`` call can afford is not where it sits. That is a reranking gap,
and it is the number ReProver's method is aimed at.

**Stage 2: if the name arrived, would it close the goal?**

This is the stage that decides whether the gap is worth closing. Three arms,
same replay environment, same 120 held-out declarations, differing only in the
name list inside the proof's own tactic:

| arm | closes | of | on the 32 where bare ``simp`` fails |
| --- | --- | --- | --- |
| proof as written (gold names) | 94 | 120 | **7** |
| proof with retrieved names swapped in | 92 | 120 | **5** |
| bare ``simp``, no names | 88 | 120 | 0 |

Retrieval is two declarations behind perfect names on the residue, so the
ranking gap found in stage 1 costs almost nothing at this size. The finding is
the ceiling, not the gap: **perfect names close 7 of the 32 goals that bare
``simp`` cannot - one in five.** Handing over the lemma Mathlib's own proof
used does not close four goals in five.

Two caveats this measurement earns and does not survive:

- **The replay environment is not Mathlib's.** The source proof itself fails to
  compile for 26 of the 120, because a file's local ``@[simp]`` lemmas and
  opens are not reconstructed. The arms are comparable to each other inside one
  environment; the absolute rates are not claims about Mathlib.
- **This corpus is the wrong residue to search for names in.** By construction
  its declarations are ones where a name was supplied, and 73% of them are
  closed by bare ``simp`` anyway - the names were needed in the file, not in
  the replay. The eight declarations the rung measurement could not close are a
  different set, and four of them are ``by grind``.

**What it rules out.** Premise ranking, as the next lever. It is measurable,
it works as well as gold names here, and gold names close a fifth of the
residue. The wall for this residue is not which lemma to hand over.

**What it points at.** The odd-numbers case measured earlier in the session:
provable in four lines, closed by nothing in the branch, and the four lines are
``induction`` + ``rw`` + ``ring``. A single tactic cannot be a proof of that
shape, however well it is chosen, and no list of names makes it one. Structure
is what is missing - which is what HTPS's search over proof steps
(arXiv 2205.11491) and Chain of States' intermediate states (arXiv 2512.10317)
are for, in that order of precedent.

## Structure: the compiler supplies the next problems (08/12/26)

Three arms closed three doors - the tactic word, the premise, the ranking of
premises - and all three shared a cause: the unit of generation was a whole
proof, expressed as one tactic. A single tactic cannot be an induction, so the
harness was not declining structure, it could not express it.

`prover/steprun.py` makes the missing object readable. A tactic macro logs the
goal state after a step:

    elab "STEPLOG" tag:str "[" t:tacticSeq "]" : tactic => do
      evalTactic t
      let gs <- getGoals
      if gs.isEmpty then logInfo m!"CLOSEDLOG {tag}"
      else for g in gs do logInfo m!"STATELOG {tag} {ppGoal g} ENDSTATELOG"

Applied to the odd-numbers declaration, `induction n` returns both cases with
their hypotheses, delimited and parseable. A frontier of candidates shares one
compile, so an expansion costs one import rather than one per step.

`prover/stepsearch.py` is breadth-first over states with the ladder demoted to
leaf policy: every node tries the rungs first, and only what they leave open is
expanded. **The gate closes it at depth 4, 5 compiles, 243 cases, 11.9 s:**

    induction n
    constructor
    rename_i h0 h1
    rw [Finset.sum_range_succ, h1]; ring

which compiles as a real proof (`ok: True`), and with the library name withheld
the same search closes nothing. That is the honest attribution: decomposition,
plus names for what Lean names itself, plus one retrieved lemma - none of the
three is sufficient alone.

Four defects the run exposed, each a measurement lesson rather than a typo:

1. **Attribution, later, is worse than none.** An error raised by one case was
   handed to the first case that had no error, so the step that worked was
   dropped for failing and a step that failed read clean. Stray diagnostics are
   now reported and blamed on nobody.
2. **`error(code):` is a second error shape.** Unknown identifiers print as
   `error(lean.unknownIdentifier):`, which the first regex did not match - a
   failed step read as a step that merely left goals open.
3. **A branch template cannot hand back its goals.** `induction n with | zero =>
   ... | succ k ih => ...` reports each open branch as *unsolved goals*, an
   error, and the tactic state comes back empty. Plain `induction n` is the form
   that yields a state, but it names the induction hypothesis `a✝`, and `a✝`
   cannot be written in a tactic ("expected token"). `rename_i` is what gives it
   a name, which makes it a step in its own right.
4. **A step that only rewrites the goal earns no child.** Without that rule the
   frontier filled with near-duplicates of one goal in different spellings -
   `2 * k + 1` against `1 + x * 2` - and the node budget went to prettier
   printing instead of progress.

Scope of the claim, stated plainly: one declaration, depth at most 4, library
names supplied by hand, no model involved. What it establishes is the mechanism
and its cost, not a rate. The measured baselines it has to be compared against
are the ladder's 301/320 at 1.04 calls and the residue's 1-of-8.

## Structure, measured: the bench was the problem (08/12/26)

The search got its ranker and its bench. The ranker is the byte model scoring
step *text*; the bench is the artifact the rung measurement left, so both arms
run on the declarations the baseline was measured on.

Both arms, and the honest reading of both, follows.

| stratum | given to the search | closed | also closed by the ladder | new | compiles/decl | wall |
|---|---|---|---|---|---|---|
| residue, artifact strata (27 rows) | 5 | 4 | 4 | **0** | 1.30 | 177 s |
| residue, corrected strata (43 rows) | 10 | 4 | 4 | **0** | 1.40 | 204 s |
| residue, corrected, model ranking | 10 | 4 | 4 | **0** | 1.33 | 396 s |
| easy sample (first 20 rows) | 8 | 5 | 4 | **0** | 1.70 | 154 s |

The search closes what the ladder already closed, at the same cost, and nothing
it did not. The ranker changes neither number and doubles the wall time.

What the ranker does change is the *proof* once: on `natAbs_sub_pos_iff` the
control closes with `rw [Int.natAbs_sub_pos_iff]` - quoting the lemma the
declaration is named after - and the model closes the same goal at the same cost
with `constructor <;> omega`, which is a derivation rather than a citation. One
item, and it is the only visible effect of the ranker anywhere in the run.

Zero-shot is the right word for it: asked about the state of the odd-numbers
problem, the model scores its winning step `rw [Finset.sum_range_succ, h1]; ring`
last of six, below `grind` and `simp`. It has nothing to say about steps, and the
measurement says so instead of assuming it.

### The bench cannot carry the comparison

Three findings, in order of how much they cost:

1. **Recorded closures for declarations that do not elaborate.** `center_prod`,
   `mulSupport_iSup`, `sup_eq_mul_oneLePart_div` and `Ico_add_one_right_eq_Icc`
   are recorded as closed at cost 2-3, and none of them elaborates when compiled
   on its own: `failed to synthesize instance of type class`. The corpus cuts a
   declaration out of its file, and a declaration that leaned on a `variable` or
   a section instance comes back unable to stand alone.
2. **Two attribution schemes, neither of them trustworthy.** A one-compile census
   of all 320 reports 33 statements that do not elaborate; the per-item probe
   rejects 33 of the 43 residue rows and 12 of the first 20 bench rows, and the
   two sets of names are *disjoint*. Attribution by span, by nearest preceding
   declaration, and one-declaration-per-file do not agree, so no denominator can
   be taken from them.
3. **The old residue was mostly not problems.** Of its 27 declarations, 22 do not
   elaborate at all. The measured `1 of 8` on that stratum was measured against
   five declarations that could be given to a model.

Consequence, stated plainly: **the 301/320 at 1.04 calls and the residue's 1-of-8
above are superseded.** They are not wrong about the ladder's tactics, they are
measured on a population that mixes real problems with statements that were never
problems. No claim about the structure arm on Mathlib's hard tail can be made
from this bench, and none is made here.

What survives is the mechanism (the odd-numbers gate, verified as a proof), its
cost (1.3-1.7 compiles per declaration, a few seconds each), and the comparative
result that is stable across both strata and both arms: no closure the ladder
could not make, and no saving on the ones it could.

### What this moves

The plan had the state corpus as phase C, after the search was measured. The
bench defect makes it the prerequisite: a declaration has to be *replayed in the
context it elaborates in* before any rate on it means anything. So C is next, and
B's rate waits for it.

## Structure: the state corpus, and what 106 pairs can say (08/12/26)

Phase B's blocker was that a declaration cut out of its file no longer elaborates,
so most of the "residue" was not a problem at all. Read forwards, the same defect
is the corpus: replay a declaration's own proof inside its own context and Lean
hands back the goals the next step has to solve.

### What the builder does

`corpus/proofsteps.py` rebuilds the `section`/`variable`/`open` frames around a
declaration, replays its proof one step at a time, and asks the compiler for the
goal state at every boundary. One compile returns every boundary of a
declaration, because each boundary is its own probe inside the same file and the
import is what costs. That price grows with the square of the step count, so
probes are capped at four, and one-step proofs — which have no boundary at all —
are filtered before the compile rather than after it.

The context is a guess until it compiles, so it is checked: a declaration whose
first replay errors is dropped and counted. Four shards, one per quarter of the
files by bucket, spend the wall clock on compiles instead of waiting on them.

| | value |
| declarations kept | 48 |
| pairs | 106 (103 train / 3 val) |
| steps per declaration | 2.21 |
| goals per state | 1.01 |
| state length | 204 characters, mean |
| declarations dropped | 23 |

The drops are honest yield, not correctness: 10 because the log call cannot be
appended after that step (`tactic has not been implemented`), 7 because an
instance the file defined nearby is stuck, and 6 for a type mismatch or a missing
field. The first is a harness defect with a known direction — probe only
boundaries whose next step is a single tactic — and the other two are the context
defect this corpus was built to remove, still refusing to be guessed at.

### Training

| | value |
| windows | 121 train, 2 val |
| held-out step CE before | 5.734 |
| held-out step CE after 300 steps | 6.616 |
| train loss at step 300 | 0.0007 |

The loss is masked to the step bytes, so the state is context and not a target.

This is memorisation, not learning. 121 windows at batch 16 for 300 steps is
about forty epochs, the train loss reaches zero, and the held-out number climbs
by 0.88 nats. **103 training documents cannot answer whether a step model ranks
better**, and the run below says exactly that.

### The re-run of Phase B, all three arms

Same stratum, same settings, same ladder file; only the ranker differs.

| arm | closed | of those, a real derivation | also closed by the ladder | new | compiles/decl |
| control, no ranker | 4/43 | 0 | 4 | 0 | 1.40 |
| zero-shot ranker | 4/43 | 1 | 4 | 0 | 1.33 |
| step-corpus ranker | **2/43** | 0 | 2 | 0 | 1.30 |

The trained ranker closes **fewer** than the control, and the two it closes are
items the ladder already closed at the same cost, so `newly=0` for the third
time. That is the expected shape of a model that memorised 103 documents: it
orders candidates by what it has seen rather than by what the goal needs, and on
states it has not seen it is worse than the untrained one.

### What this says, and what it does not

The corpus pipeline works and is gated (proofsteps 20/20, steprun 11/11,
train_steps 10/10, 9/9 suites), and it produces states that are the real goals
Lean was holding. It does not yet produce enough of them to train on, and the
measurement of a trained ranker is therefore a measurement of the corpus size.

The scale needed is set by the parameter count that has to be beaten, not by
taste: the branch's core is 3M parameters, and a corpus that fills its context
window without repeating it is thousands of declarations, not 48. The builder's
cost per declaration is the thing to attack first — the batched-probe design pays
the import once per declaration and then re-elaborates the statement once per
boundary, which is the square that makes thousands unreachable today.

## Structure: the residue was mostly not problems (08/12/26)

Round 2 left the denominator as a guess. It is now measured, one compile per row,
the declaration and `skip` and nothing else: **3 of the 43 residue rows elaborate.**
The other 40 name variables nobody bound — the `variable` block of the section they
were cut out of — and Lean reports them as `unknown identifier`,
`failed to synthesize instance of type class`, or `expected token`. They are not hard
problems; they are not problems.

The bench's own per-row check put that number at 10 and is wrong in the same
direction the one-compile census was wrong: `Periodic.sub_eq'` carries
`(h : Periodic f c) : f (c - x) = f (-x)` with `f`, `c` and `x` unbound, and the
bench recorded no reason for it.

On the three that elaborate:

| row | ladder | control | zero-shot | step-corpus (106 pairs) |
| --- | --- | --- | --- | --- |
| `map_natCast_smul` | never | open | open | open |
| `abs_le_one_iff` | 2 | closed | closed | closed |
| `abs_sub_lt_of_lt_lt` | 2 | open | open | open |

One closure, every arm, on a row the ladder closes too. So across every denominator
this bench can offer — 27 rows (4 closed), 43 rows (4), 3 rows (1) — **no arm has
ever closed anything the ladder could not**, and the objective's win condition, five
of the 27, has no five to reach.

### The arms could not reach their own leaf policy

The candidate list for one real state is 65 steps long and the first rung sits at
index 42. The arms keep the ranked head, `--top 5`, so **no arm was offered a single
ladder rung**: the leaf policy the plan specifies was cut off before the search could
try it. The comparison between arms was therefore measuring the cut, not the ranking.

`stepsearch.shortlist` now appends the ladder after the ranked head, so a ranker
still orders the shapes and the rungs are always reachable. Gates: 31/31.

### Why the tail does not fall, in three rows

Each row below is one of the three that elaborate, and its proof in Mathlib names
what the step needed:

- `map_natCast_smul` — proof is `simp only [Nat.cast_smul_eq_nsmul, map_nsmul]`.
  Retrieval's top ten are all `map_*` siblings, ending with the declaration itself.
  Neither needed lemma is offered. **Retrieval.**
- `Periodic.sub_eq'` — proof is `simpa using h (-x)`, and retrieval's top hit *is*
  `Function.Periodic.sub_eq'`. The candidate shapes are `rw [name]`, `simp [name]`,
  `exact name`, so a lemma that closes a goal by application cannot be used.
  **Candidate generation.**
- `log_four_eq` — proof is `by norm_num [← log_rpow]`. The needed lemma is not
  retrieved, and neither `norm_num [name]` nor a backward `← name` is a shape.
  **Both.**

### The corpus builder, made cheap

The state log is a tactic, so it can sit between the steps of one `by` block: the
statement is elaborated once instead of once per boundary. A declaration now costs a
statement plus its steps rather than their product, and one declaration yields every
state in it — `cardinalMk_lift_le_mul` gave 7 pairs from one compile where the old
path gave 1.

Three shards, 150 declarations, ~12 minutes: **586 pairs**, 3.9 per declaration,
578 train / 8 held out. Training on it:

| corpus | pairs | held-out step CE |
| --- | --- | --- |
| round 2 | 106 | 5.734 → 6.616 (memorises) |
| this round | 586 | **6.729 → 2.449** |

Four and a third nats on ten held-out windows: the model does learn the question once
it is asked with enough documents, which is what round 2 could not show.

### What this changes

The bench cannot evaluate B, and the reason is structural rather than statistical:
its residue is 93% statements that do not compile. The fix is the corpus that was
just built — a declaration replayed from Mathlib has a statement known to elaborate,
because its own proof ran in it. So the residue for the next measurement comes from
`proofsteps`, not from a scan that cuts declarations out of their files.

### What the bench was actually proving

The root probe of `Periodic.sub_eq'` elaborated, and the state it reported began
`f : ℤ → β✝, c x : ℤ`. The declaration says `f : α → β`. Lean had bound the free
names *itself*, to defaults, because `autoImplicit` fills in whatever it is not told
— so the bench was grading a theorem nobody wrote: true, one line, and not the
declaration it came from.

That is the difference between its counter and a plain compile (10 open against 6),
and the prelude now sets `autoImplicit false`, so a statement that needs the context
it was cut from fails and is counted instead of being replaced by an easier one.

Re-run of the control arm under the strict prelude, ladder included:

| | rows | elaborate | closed | also closed by the ladder | new | compiles/decl |
| --- | --- | --- | --- | --- | --- | --- |
| before | 43 | 10 | 4 | 4 | 0 | 1.40 |
| strict | 43 | 6 | 3 | 3 | 0 | 1.14 |

The row that vanished is `insert_Ico_right_eq_Ico_add_one`: its fourth closure was a
closure of the invented statement. So of the two closures this bench ever credited
beyond the ladder, one was phantom and the others were the same four rows the ladder
closes in two rungs.

**The residue has six problems in it, three of which close.** The win condition cannot
be evaluated here, and not because the search is weak: there is nothing to win.

### The ranker, on the six that are problems

Same stratum, same budget, strict prelude, ladder reachable:

| arm | elaborate | closed | also closed by the ladder | new | compiles/decl |
| --- | --- | --- | --- | --- | --- |
| control | 6 | 3 | 3 | 0 | 1.14 |
| step corpus (586 pairs, held-out CE 2.45) | 6 | **2** | 2 | 0 | 1.14 |

The trained ranker closes one fewer than the control. Its held-out objective went
from 6.73 to 2.45, so it learned to write steps; it did not learn to choose between
them on six rows, and on this sample the choice it makes is worse than the list's own
order. That is a one-row difference on six rows and means little on its own — what it
does say is that the corpus can now be built at a size where the question is
answerable, which it could not be last round.

## Structure: the ranker does choose, once its style prior is cancelled (08/12/26)

### The held-out split was eight pairs

The split holds out whole files, which is right - two steps of one declaration
share a state - but the stop rule was a hash threshold over filenames, and on
this corpus it sent eight files carrying eight pairs to val. The val number from
round 3, 2.449 held-out CE, was measured on ten windows of text.

The stop changed and nothing else: files are still whole and still ordered by a
stable hash, but the threshold is now the share of *pairs*, not of filenames.

| | round 3 | now |
| | 8 val pairs | 49 val pairs (537 train) |
| held-out step CE | 2.449 on 10 windows | **2.323** on 49 pairs / 64 windows |

Base CE on this task is 7.495, so the model does learn step prediction: 5.17
nats of it.

### Writing a step and choosing one are different questions

The search does not ask the model to write a candidate - the candidates are
generated from retrieved names and the ladder - it asks it to *order* them. That
is measurable off the corpus with no Lean in the loop: take a state, put the step
Mathlib took at it beside nine steps taken at other states, and ask whether the
true one comes first. `prover/stepchoice.py`, 19 gates, chance 1 in 10.

| arm | hit@1 | hit@3 (mean of 4 draws) |
| shuffle (no information) | 4-14% | **27.6%** |
| zero-shot, prior cancelled | 10-14% | **34.0%** |
| step-corpus, raw score | 2.0% | **8.2%** |
| step-corpus, prior cancelled | 14-22% | **43.4%** (38.8-46.9) |

The raw trained score is *below chance*: it puts the true step first 2% of the
time where guessing gets 10%. The per-pair dump says why. Its winners are 38
distinct steps out of 49, so it reads the state, but what it reads is style: the
picked steps are `rw [...]`, `intro x y`, `finprod_curry` - short, idiomatic, and
from other declarations - while the true steps are `have ... by induction`,
multi-line `obtain`, `refine <...>`. A byte model scores how much a step looks
like Mathlib, and a structured step never wins that contest.

Cancelling the prior - subtracting each candidate's score with no state in the
prompt - removes exactly that term. The trained ranker then lands above chance at
three on every draw, and above the zero-shot arm's mean.

### What this does and does not establish

It establishes that the state-conditioned score carries ranking information, and
that the pre-correction number was an artifact of style. It does not establish a
rate: 49 pairs, four draws, 43.4% against 34.0% with ranges that overlap
(38.8-46.9 against 24.5-40.8). Two standard errors separate the means and nothing
separates the distributions.

So the corpus shows *signal of the kind D is gated on, at a size that cannot
carry a decision*. The next measurement that matters is not a bigger number here
but a harder one: whether a shortlist ordered this way closes goals the ladder
cannot, which needs a bench whose statements elaborate - and replaying a
declaration establishes exactly that, because its own proof ran in it.

## Structure: three ways the harness graded a statement nobody wrote (08/12/26)

The bench this branch needs has to admit a row before it measures it, and this
round built the admission test: replay the proof the row came from, and keep the
row only if its last step still closes the goal from the prefix. Three defects
surfaced, and the third had been in every batched measurement this branch made.

**A multi-line step lost its indentation.** A step is often several lines -
`constructor` and the bullets under it, an `induction` and its cases - and
handing it to the state macro as an argument indented only its first line, so the
bullets arrived at column zero and Lean answered `unexpected token '·'` instead
of running a tactic. A step is now emitted as a normal tactic line and the log
follows it. On the same sample, rows that replayed went from 2 of 6 to 6 of 10.

**A universe was declared once per case.** `universe u` and `variable` are scoped
by a section and by nothing else, so writing a declaration's context at the top
level of a batch file failed from the second case on with `a universe level named
uι has already been declared`. Each case now opens its own section. Before that,
`mul_one` closed when compiled alone and failed when batched: the search was being
charged for the harness's file.

**The search gave its root the context and its children none.** `search` passed
`ctx` to the root probe and to none of the batched candidates, so every child
elaborated a *different* statement - the context lines gone, the free names bound
by `autoImplicit`. This is the round-3 bench's defect one layer down, and it is
why `mul_one` reported twenty-one candidates of which none closed while the same
twenty-one compiled by hand closed one.

### The bench, and what it says

Rows are Mathlib declarations of two to six steps, admitted only if they replay,
started one step from the end:

| | control | PMI ranker |
| --- | --- | --- |
| rows | 20 | 20 |
| replay (admission) | 15 | 15 |
| true last step was a rung | 2 | 2 |
| true last step was among the candidates | 2 | 2 |
| closed | **4** | **4** |
| closed by Mathlib's own step | 2 | 0 |
| compiles per row | 2.7 | 2.7 |

Four of fifteen, both arms, and the ranker's four are not the file's four: where
it closes, it closes by a step Mathlib did not use. On fifteen rows that is a
tie. It is also the first closure number in this branch measured only on
statements that elaborate.

The five rows that did not replay are those whose context depends on a top-level
`instance`, which the collector deliberately will not splice: half a copied
instance command is a syntax error, and a row lost at admission is cheaper than a
row whose statement silently changed.

Two things this does not say. Fifteen rows cannot separate four closures from
five, which is the same power limit the choice metric had at 49 pairs. And the
ranker was trained on this corpus, so its closures are not out-of-sample - the
row's own file is in the training split about as often as not.

## The prelude, the lift, and a cross-fit (08/12/26)

Three things: the statement guard the bench was missing, an admission lift that
measurement refused, and the choice metric re-estimated over every pair instead
of the eighth that happened to land in validation.

### Strictness costs nothing on this sample, and closes the hole

`steprun.DEFAULT_PRELUDE` did not set `autoImplicit false`, so a row whose
context was incomplete could still elaborate, with Lean binding the free names
itself - the defect round 3 found in the residue bench, still open in the bench
that replaced it. It is set now, and on the same twenty declarations with the
same step cap nothing moves:

| prelude | admitted | closed | closed by Mathlib's step |
| --- | --- | --- | --- |
| `autoImplicit` on | 15 of 20 | 4 | 2 |
| `autoImplicit` off | 15 of 20 | 4 | 2 |

So those fifteen rows were genuine, and the hole was latent rather than active
here. What the change buys is the next sample: a statement that needs context it
was not given now fails admission and is counted, instead of being replaced by a
theorem nobody wrote.

### The admission lift that measurement refused

Five rows are lost because their context contains a top-level `instance`, and
lifting those looked like free yield. It was not:

- A lifted instance re-declares a name the imported file already has:
  `` `LinearMap.mul''` has already been declared ``.
- A multi-line instance's first line puts the following `variable` into term
  position: `unexpected token 'variable'; expected term`.

Both are counted rather than hidden, which is why the lift is not in the builder.
What survived is the guard that refuses to lift the first line of a block: a
command continues on a line indented deeper than its own, which is Lean's layout
rule, so the collector asks the file instead of guessing from the text.

### The cross-fit

The 43.4% of round 4 rested on forty-nine pairs. With 586 pairs in the corpus and
only eight percent held out, most of it could not be used to measure anything - a
model scores its own training pairs by memorising them. Cutting the corpus into
folds by file, and scoring each fold with a model trained on the others, spends
all of it: every pair is scored exactly once, always by a model that has not seen
its file.

Fold 0 of three, with the whole corpus: 160 pairs held out, 426 on the training
side, held-out CE 7.6881 -> 3.3545 under the same recipe as the single-split run.

| arm | hit@1 | hit@3 |
| --- | --- | --- |
| shuffle (no information) | 9.4% | 31.9% |
| zero-shot | 11.3% | 25.0% |
| zero-shot, prior cancelled | 11.3% | 34.4% |
| trained, raw score | 6.9% | 11.9% |
| **trained, prior cancelled** | **21.2%** | **46.3%** |

The raw score is still *below* chance, which is round 4's finding reproduced at
three times the sample: a byte model scores how much a step looks like Mathlib,
and the structured step the goal wanted loses that contest. Cancelling the
prior the state did not contribute lifts the trained ranker to 2.3 times the
shuffle rate at one and to 46.3% at three, where the base model with the same
correction reaches 34.4%. At 160 pairs the interval on 21.2% is about 15-28%, and
shuffle's 9.4% sits outside it.

One fold is one estimate, not three. Fold 1 of three: 174 pairs held out, 412 on
the training side, held-out CE 7.767 -> 3.082.

| arm | fold 0 (160) | fold 1 (174) | pooled (334) |
| --- | --- | --- | --- |
| shuffle (no information) | 9.4% / 31.9% | 9.2% / 31.6% | 9.3% / 31.7% |
| zero-shot | 11.3% / 25.0% | 13.8% / 33.9% | 12.6% / 29.6% |
| zero-shot, prior cancelled | 11.3% / 34.4% | 17.2% / 33.9% | 14.4% / 34.1% |
| trained, raw score | 6.9% / 11.9% | 5.2% / 9.2% | 6.0% / 10.5% |
| **trained, prior cancelled** | **21.2% / 46.3%** | **14.4% / 42.5%** | **17.7% / 44.3%** |

Pooled weights each fold's printed rate by its pair count, and the folds are the
record rather than this line. At 334 pairs the interval on 44.3% is 39-50% and
shuffle's 31.7% sits well outside it; at one, 17.7% carries 14-22% against 9.3%.
Two folds agree that the trained ranker with the prior cancelled clears chance,
and they disagree on how far: fold 1 is a third weaker at one, which is what a
fold whose training side is four hundred pairs should look like.

Fold 2 never ran - it was killed with the session that started it, which is the
honest state of it - so the third of the corpus is unmeasured.
