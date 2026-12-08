"""Whether the model chooses the step, or only writes one.

Writing a step and choosing a step are different questions, and the search only
asks the second: the candidate list is generated from the retrieved names and
the ladder, so every step it might take is already in its hand. What the ranker
has to do is put the step that closes the goal above the ones that do not.

The corpus makes that measurable without compiling anything. Every pair is a
state and the step Mathlib took at it, so a candidate list can be built from the
true step and steps taken at *other* states, and the question becomes whether
the true one comes first. That is the same score the search uses, on the same
checkpoint, with no Lean in the loop:

    python stepchoice.py --split val --ckpt /data/ornith-byte/runs/steps-v2.pt

The ``shuffle`` arm orders the candidates by a hash of their text and exists to
calibrate the harness: it is a ranker with no information, so it must land near
one in ten and anything else means the candidate construction is leaking the
answer.

A hit at three is reported beside a hit at one because the search keeps a head
of five rather than a single step, and a correct step two places down is still
usable.
"""

import json
import os
import random
import sys
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

CORPUS = os.environ.get("PROOFSTEPS", "/data/ornith-byte/proofsteps2")


def pairs(path=None, split=None):
    """The corpus rows, optionally one side of the split."""
    rows = []
    with open(os.path.join(path or CORPUS, "pairs.jsonl"),
              encoding="utf-8") as fh:
        for line in fh:
            row = json.loads(line)
            if split and row["split"] != split:
                continue
            rows.append(row)
    return rows


def pool_of(rows):
    """The distinct steps, which is what a distractor is drawn from."""
    return sorted({row["step"] for row in rows})


def candidates(true, pool, k, seed):
    """The true step first, then ``k`` steps taken somewhere else.

    Deterministic in the seed so two arms see the identical list: a difference
    between arms is then a difference in the ranking and not in the draw.
    """
    rng = random.Random(seed)
    out, seen = [true], {true}
    guard = 0
    while len(out) < k + 1 and guard < 10000:
        guard += 1
        text = pool[rng.randrange(len(pool))]
        if text in seen:
            continue
        seen.add(text)
        out.append(text)
    return out


def shuffle_rank(state, steps):
    """A ranker with no information: calibration, not a baseline to beat."""
    return [zlib.crc32(("%s\0%s" % (state, step)).encode()) / 2.0 ** 32
            for step in steps]


def conditioned(rank, neutral=""):
    """Score a step by what the state adds to it, not by what it looks like.

    The raw score asks how likely the step's bytes are after the state, and a
    model trained on a few files of Mathlib answers mostly with how likely that
    *style* of step is: short idiomatic tactics outscore the structured step the
    goal actually wanted, which is what the per-pair dump showed. Subtracting
    the step's score with no state in the prompt removes that prior and leaves
    the part the state contributed - the same correction a language model needs
    before its likelihoods can be read as preferences over candidates.
    """
    def scoring(state, steps):
        here = rank(state, steps)
        alone = rank(neutral, steps)
        return [a - b for a, b in zip(here, alone)]

    return scoring


def evaluate(rank, rows, pool, k=9, seed=0):
    """How often the true step comes first, and how often in the top three."""
    hit1 = hit3 = 0
    for i, row in enumerate(rows):
        cand = candidates(row["step"], pool, k, seed * 100003 + i)
        scores = rank(row["state"], cand)
        order = sorted(range(len(cand)), key=lambda j: -scores[j])
        if order and order[0] == 0:
            hit1 += 1
        if 0 in order[:3]:
            hit3 += 1
    n = len(rows)
    return {"pairs": n, "hit1": hit1, "hit3": hit3,
            "rate1": round(hit1 / n, 3) if n else None,
            "rate3": round(hit3 / n, 3) if n else None}


def main():
    import argparse

    import steprank

    ap = argparse.ArgumentParser()
    ap.add_argument("--corpus", default=CORPUS)
    ap.add_argument("--split", default="val",
                    help="val, train, or empty for both")
    ap.add_argument("--arm", default="all",
                    choices=["all", "shuffle", "zero-shot", "zero-shot-pmi",
                             "trained", "trained-pmi"])
    ap.add_argument("--ckpt", default=None)
    ap.add_argument("--k", type=int, default=9)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--limit", type=int, default=0,
                    help="cap the pairs, for a quick look")
    a = ap.parse_args()

    splits = [a.split] if a.split else ["train", "val"]
    ranks = {}
    if a.arm in ("all", "shuffle"):
        ranks["shuffle"] = shuffle_rank
    if a.arm in ("all", "zero-shot"):
        ranks["zero-shot"] = steprank.step_ranker(None)
    if a.arm in ("all", "zero-shot-pmi"):
        ranks["zero-shot-pmi"] = conditioned(steprank.step_ranker(None))
    if a.arm in ("all", "trained"):
        ranks["trained"] = steprank.step_ranker(a.ckpt)
    if a.arm in ("all", "trained-pmi"):
        ranks["trained-pmi"] = conditioned(steprank.step_ranker(a.ckpt))

    for split in splits:
        rows = pairs(a.corpus, split)
        if a.limit:
            rows = rows[:a.limit]
        if not rows:
            print("STEPCHOICE-SKIP %s (no pairs)" % split)
            continue
        # The distractor pool is the whole corpus, not the split: a step taken
        # at a training state is a fair distractor for a held-out one, and
        # drawing from the split alone would shrink the pool to nothing.
        pool = pool_of(pairs(a.corpus, None))
        for name, rank in ranks.items():
            got = evaluate(rank, rows, pool, a.k, a.seed)
            print("STEPCHOICE %s %-9s %s" % (split, name, json.dumps(got)))
    print("STEPCHOICE-DONE")


if __name__ == "__main__":
    main()
