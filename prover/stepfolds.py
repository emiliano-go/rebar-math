"""Score every pair with a model that has not seen its file.

The held-out choice number was 43.4% against 27.6% for chance, measured on the
forty-nine pairs that landed in the validation split. Forty-nine pairs cannot
separate forty-three from thirty-four, and the ranges overlapped, so the signal
that was supposed to gate expert iteration could not carry the decision it was
for.

The corpus holds ten times that many pairs. Evaluating them all is not possible
with one checkpoint - a model scores its own training pairs by memorising them,
which is exactly the number that misleads - so the corpus is cut into folds by
file and each fold is scored by a model trained on the others. Every pair is
scored once, always out of fold, and the estimate is over the whole corpus
rather than over the eighth that happened to be held out.

Folds are cut by file because two states of one proof share the context between
them; a fold boundary inside a proof would leak a neighbour's state into the
training side. The cut reuses the corpus's own bucket so it cannot disagree with
the split the trainer already made.

The training-free arms are measured inside the same loops, on the same pairs and
with the same distractor draws, because a rate compared against a different
sample is not a comparison.
"""

import argparse
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "corpus"))
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))
sys.path.insert(0, os.path.join(HERE, os.pardir, "training"))

TRAIN = os.path.join(os.path.abspath(
    os.path.join(HERE, os.pardir, "training")), "train_steps.py")


def bucket_of(rel):
    """The corpus's bucket for a path, so a fold cannot straddle its split."""
    import leancorpus
    return leancorpus.bucket(rel)


def assign_folds(rows, k, bucket=None):
    """One fold index per pair, constant within a file."""
    bucket = bucket or bucket_of
    names = sorted({row["file"] for row in rows}, key=bucket)
    where = {name: i % k for i, name in enumerate(names)}
    return [where[row["file"]] for row in rows]


def wilson(hits, n, z=1.96):
    """The interval a rate deserves at the sample it was measured on."""
    if not n:
        return (0.0, 0.0)
    p = hits / float(n)
    d = 1.0 + z * z / n
    mid = (p + z * z / (2.0 * n)) / d
    half = z * ((p * (1.0 - p) / n + z * z / (4.0 * n * n)) ** 0.5) / d
    return (max(0.0, mid - half), min(1.0, mid + half))


def pooled(results):
    """One rate over the folds, with the interval its size earns."""
    n = sum(r["pairs"] for r in results)
    if not n:
        return {"pairs": 0}
    one = sum(r["hit1"] for r in results)
    three = sum(r["hit3"] for r in results)
    return {"pairs": n, "hit1": one, "hit3": three,
            "rate1": round(one / float(n), 3), "rate3": round(three / float(n), 3),
            "ci1": tuple(round(v, 3) for v in wilson(one, n)),
            "ci3": tuple(round(v, 3) for v in wilson(three, n))}


def write_fold(rows, folds, which, out):
    """A corpus whose training side is every fold but one."""
    import proofsteps
    from core import PlainWriter
    sizes = {}
    for name in ("train", "val"):
        os.makedirs(os.path.join(out, name), exist_ok=True)
    for name, held in (("train", False), ("val", True)):
        writer = PlainWriter(os.path.join(out, name))
        for row, fold in zip(rows, folds):
            if (fold == which) == held:
                writer.add_doc(proofsteps.document(row).encode())
        sizes[name] = writer.close()
    return sizes


def train_fold(corpus_dir, ckpt, log, steps, seed, batch=16, seq=256,
               timeout=1800):
    """One fold's checkpoint, trained from the branch's base model.

    The batch and window are arguments because a fold has to be trained the same
    way the whole corpus was: the first attempt here used the trainer's defaults
    and reached a held-out CE of 6.60 where the single-split run reached 2.32, so
    the arms would have been compared under different recipes.
    """
    cmd = [sys.executable, TRAIN, "--corpus", corpus_dir, "--out", ckpt,
           "--log", log, "--steps", str(steps), "--seed", str(seed),
           "--batch", str(batch), "--seq", str(seq)]
    got = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    if not os.path.exists(ckpt):
        raise SystemExit("training failed for %s\n%s"
                         % (corpus_dir, got.stdout[-2000:] + got.stderr[-2000:]))
    for line in got.stdout.splitlines():
        if line.startswith("STEPS-"):
            print("  " + line, flush=True)
    return ckpt


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--corpus", default="/data/ornith-byte/proofsteps2")
    ap.add_argument("--folds", type=int, default=3)
    ap.add_argument("--steps", type=int, default=400)
    ap.add_argument("--batch", type=int, default=16)
    ap.add_argument("--seq", type=int, default=256)
    ap.add_argument("--k", type=int, default=9, help="distractors per pair")
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--work", default="/data/ornith-byte/folds")
    ap.add_argument("--out", default=None)
    a = ap.parse_args()

    import stepchoice
    import steprank

    rows = [json.loads(line) for line
            in open(os.path.join(a.corpus, "pairs.jsonl"), encoding="utf-8")]
    folds = assign_folds(rows, a.folds)
    pool = stepchoice.pool_of(rows)
    base = steprank.step_ranker(None)
    print("cross-fit %d pairs, %d folds, %d distractors"
          % (len(rows), a.folds, a.k), flush=True)

    arms = {}
    for which in range(a.folds):
        part = [r for r, f in zip(rows, folds) if f == which]
        mine = os.path.join(a.work, "k%d" % a.folds, "f%d" % which)
        sizes = write_fold(rows, folds, which, mine)
        print("fold %d: %d held out, %d on the training side (%s)"
              % (which, len(part), len(rows) - len(part),
                 ", ".join("%s %s" % (k, v) for k, v in
                           sorted(sizes.items()))), flush=True)
        ckpt = train_fold(mine, os.path.join(mine, "model.pt"),
                          os.path.join(mine, "train.jsonl"), a.steps, a.seed,
                          batch=a.batch, seq=a.seq)
        trained = steprank.step_ranker(ckpt)
        got = {
            "shuffle": stepchoice.evaluate(stepchoice.shuffle_rank, part, pool,
                                           a.k, a.seed),
            "zero-shot": stepchoice.evaluate(base, part, pool, a.k, a.seed),
            "zero-shot-pmi": stepchoice.evaluate(stepchoice.conditioned(base),
                                                 part, pool, a.k, a.seed),
            "trained": stepchoice.evaluate(trained, part, pool, a.k, a.seed),
            "trained-pmi": stepchoice.evaluate(stepchoice.conditioned(trained),
                                               part, pool, a.k, a.seed),
        }
        for arm, result in got.items():
            arms.setdefault(arm, []).append(result)
            print("  %-14s hit@1 %-6s hit@3 %s"
                  % (arm, result["rate1"], result["rate3"]), flush=True)

    print("\n| arm | pairs | hit@1 | hit@3 | hit@3 95% |")
    print("| --- | --- | --- | --- | --- |")
    table = {}
    for arm in ("shuffle", "zero-shot", "zero-shot-pmi", "trained",
                "trained-pmi"):
        if arm not in arms:
            continue
        got = pooled(arms[arm])
        table[arm] = got
        print("| %s | %d | %.1f%% | %.1f%% | %.1f-%.1f |"
              % (arm, got["pairs"], 100 * got["rate1"], 100 * got["rate3"],
                 100 * got["ci3"][0], 100 * got["ci3"][1]), flush=True)

    if a.out:
        with open(a.out, "w", encoding="utf-8") as fh:
            json.dump({"pairs": len(rows), "folds": a.folds, "k": a.k,
                       "steps": a.steps, "seed": a.seed, "pooled": table},
                      fh, indent=2)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
