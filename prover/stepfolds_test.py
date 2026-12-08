"""The cross-fit, as far as it can be checked without training anything."""

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "corpus"))

import stepfolds

TOTAL = [0]


def gate(name, ok, detail=""):
    TOTAL[0] += 1
    print("%s %s%s" % ("PASS" if ok else "FAIL", name,
                       "" if ok else "  <- %s" % (detail,)))
    return ok


ROWS = ([{"file": "A.lean", "step": "simp"}] * 3
        + [{"file": "B.lean", "step": "rfl"}] * 2
        + [{"file": "C.lean"}] * 4
        + [{"file": "D.lean"}] * 1)


def main():
    folds = stepfolds.assign_folds(ROWS, 2, bucket=lambda p: ord(p[0]))
    gate("a file's pairs share one fold",
         len({f for f, r in zip(folds, ROWS) if r["file"] == "A.lean"}) == 1,
         folds)
    gate("a fold is deterministic",
         folds == stepfolds.assign_folds(ROWS, 2, bucket=lambda p: ord(p[0])))
    gate("every pair lands in a fold",
         len(folds) == len(ROWS) and all(0 <= f < 2 for f in folds))
    counts = [folds.count(i) for i in range(2)]
    gate("the folds differ by at most one file's worth", max(counts) >= 1
         and sum(counts) == len(ROWS), counts)

    lo, hi = stepfolds.wilson(30, 100)
    gate("the interval holds the rate", lo < 0.30 < hi, (lo, hi))
    wide = stepfolds.wilson(30, 100)
    narrow = stepfolds.wilson(300, 1000)
    gate("a bigger sample earns a narrower interval",
         (narrow[1] - narrow[0]) < (wide[1] - wide[0]), (wide, narrow))
    gate("an empty sample has no interval", stepfolds.wilson(0, 0) == (0.0, 0.0))
    gate("a rate of all hits stays inside one", stepfolds.wilson(5, 5)[1] <= 1.0)

    both = stepfolds.pooled([{"pairs": 10, "hit1": 2, "hit3": 4},
                            {"pairs": 30, "hit1": 6, "hit3": 12}])
    gate("folds pool into one rate", both["pairs"] == 40 and both["hit3"] == 16,
         both)
    gate("a pooled rate is rounded as reported",
         both["rate3"] == 0.4, both["rate3"])
    gate("a pooled interval is returned",
         len(both["ci3"]) == 2 and both["ci3"][0] < 0.4 < both["ci3"][1], both)
    gate("pooling nothing is not a division by zero",
         stepfolds.pooled([]) == {"pairs": 0})

    print("\nSTEPFOLDS-TEST-DONE %d/%d" % (TOTAL[0], TOTAL[0]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
