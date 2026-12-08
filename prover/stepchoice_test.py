"""Gates for the choice metric: what a candidate list is, and who wins it.

The metric is only worth reporting if the list is honest, so these gates hold
the list fixed: the true step comes first, the distractors are distinct and
never the true step, and the same seed draws the same list. The scoring arms are
then gated against rankers whose answer is known, because a metric that cannot
report 100% for a perfect ranker cannot be trusted at 30% for a real one.

The pool needs more steps than any single draw so that a rank can be placed
third or fourth; with ties the sort is stable and would let the true step win
without the ranker having said anything.
"""

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))

import stepchoice  # noqa: E402

TOTAL = [0]
FAILED = [0]


def gate(name, ok, detail=""):
    TOTAL[0] += 1
    if not ok:
        FAILED[0] += 1
    print("%s %s%s" % ("PASS" if ok else "FAIL", name,
                       ("" if ok else "  <- " + str(detail)) if detail else ""))
    return ok


STEPS = ["decide", "norm_num", "omega", "positivity", "rfl", "ring", "simp"]
ROWS = [{"state": "|- goal %d" % i, "step": step, "split": "train",
         "file": "A.lean"} for i, step in enumerate(STEPS)]
ROWS.append({"state": "|- held out", "step": "exact h", "split": "val",
             "file": "B.lean"})


def main():
    pool = stepchoice.pool_of(ROWS)
    gate("the pool is the distinct steps, sorted",
         pool == sorted(STEPS + ["exact h"]), pool)

    cand = stepchoice.candidates("simp", pool, 2, seed=1)
    gate("the true step is first", cand[0] == "simp", cand)
    gate("a distractor is never the true step", cand.count("simp") == 1, cand)
    gate("the list is one longer than the distractors asked for",
         len(cand) == 3, cand)
    gate("a distractor is drawn from the pool",
         all(step in pool for step in cand), cand)
    gate("the same seed draws the same list",
         stepchoice.candidates("simp", pool, 2, seed=1) == cand,
         stepchoice.candidates("simp", pool, 2, seed=1))
    gate("a different seed draws a different list",
         stepchoice.candidates("simp", pool, 4, seed=1)
         != stepchoice.candidates("simp", pool, 4, seed=2))
    gate("a pool too small stops rather than repeats",
         len(stepchoice.candidates("simp", ["simp"], 3, seed=0)) == 1,
         stepchoice.candidates("simp", ["simp"], 3, seed=0))

    # A ranker that has the answer must score 100%, or the metric is broken.
    perfect = lambda state, steps: [1.0 if i == 0 else 0.0
                                    for i in range(len(steps))]
    got = stepchoice.evaluate(perfect, ROWS, pool, k=3)
    gate("a perfect ranker hits first every time",
         got["hit1"] == len(ROWS) and got["rate1"] == 1.0, got)

    # A ranker that always prefers the second candidate must hit nothing.
    wrong = lambda state, steps: [0.0 if i == 0 else 1.0
                                  for i in range(len(steps))]
    got = stepchoice.evaluate(wrong, ROWS, pool, k=3)
    gate("a ranker that prefers a distractor hits nothing", got["hit1"] == 0,
         got)

    # Ending up second is a miss at one and a hit at three.
    second = lambda state, steps: [1.0 if i == 1 else 0.0
                                   for i in range(len(steps))]
    got = stepchoice.evaluate(second, ROWS, pool, k=3)
    gate("a true step in the top three counts at three and not at one",
         got["hit1"] == 0 and got["hit3"] == len(ROWS), got)

    third = lambda state, steps: [1.0 if i == 2 else 0.0
                                  for i in range(len(steps))]
    got = stepchoice.evaluate(third, ROWS, pool, k=3)
    gate("third place is inside three", got["hit3"] == len(ROWS), got)

    # Three candidates above it is what puts the true step outside the top
    # three; one preferred distractor only puts it second, which is a hit.
    below = lambda state, steps: [0.0 if i == 0 else 1.0
                                  for i in range(len(steps))]
    got = stepchoice.evaluate(below, ROWS, pool, k=4)
    gate("a true step behind three others is outside three", got["hit3"] == 0,
         got)

    # A step's raw score can be dominated by how idiomatic it looks. The
    # correction is meant to cancel exactly that and leave the state's share.
    style = lambda state, steps: [(-1.0 if i == 0 else 4.0 - i)
                                  for i in range(len(steps))]
    speaker = lambda state, steps: [(-1.0 + (2.0 if state else 0.0)) if i == 0
                                    else 4.0 - i
                                    for i in range(len(steps))]
    got = stepchoice.evaluate(style, ROWS, pool, k=3)
    gate("a style prior alone can outrank the true step", got["hit1"] == 0,
         got)
    got = stepchoice.evaluate(stepchoice.conditioned(speaker), ROWS, pool,
                              k=3)
    gate("cancelling the prior lets the state decide",
         got["hit1"] == len(ROWS), got)
    got = stepchoice.evaluate(speaker, ROWS, pool, k=3)
    gate("without the correction the prior still wins", got["hit1"] == 0, got)

    a = stepchoice.shuffle_rank("|- x", ["simp", "ring"])
    b = stepchoice.shuffle_rank("|- x", ["simp", "ring"])
    gate("the calibration ranker is deterministic", a == b, (a, b))
    gate("the calibration ranker scores in the unit interval",
         all(0.0 <= s < 1.0 for s in a), a)
    gate("the calibration ranker knows which state it is at",
         stepchoice.shuffle_rank("|- x", ["simp"])
         != stepchoice.shuffle_rank("|- y", ["simp"]),
         stepchoice.shuffle_rank("|- x", ["simp"]))

    print("STEPCHOICE-DONE %d/%d" % (TOTAL[0] - FAILED[0], TOTAL[0]))


if __name__ == "__main__":
    main()
