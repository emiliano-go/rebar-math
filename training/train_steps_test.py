"""Gates for the step trainer: what it is scored on, and how it is scheduled.

Pure, and no checkpoint: the training loop itself is checked by running it and
reading the curve.
"""

import argparse
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))

import train_steps  # noqa: E402

TOTAL = [0]


def gate(name, ok, detail=""):
    TOTAL[0] += 1
    print("%s %s%s" % ("PASS" if ok else "FAIL", name,
                       ("" if ok else "  <- " + str(detail)) if detail else ""))
    return ok


def masked(ids):
    mask = train_steps.step_mask(np.frombuffer(ids, dtype=np.uint8))
    return bytes(np.frombuffer(ids, dtype=np.uint8)[mask]).decode()


def main():
    gate("the target is the step and not the state",
         masked(b"STATE M : Type\nSTEP simp\n") == "simp",
         masked(b"STATE M : Type\nSTEP simp\n"))
    gate("the marker is given rather than predicted",
         "STEP" not in masked(b"STATE x\nSTEP ring\n"))
    gate("two documents in one window both contribute",
         masked(b"STATE a\nSTEP simp\nSTATE b\nSTEP ring\n") == "simpring",
         masked(b"STATE a\nSTEP simp\nSTATE b\nSTEP ring\n"))
    gate("a multi-word step is scored whole",
         masked(b"STATE a\nSTEP rw [map_add, mul_one]\n")
         == "rw [map_add, mul_one]",
         masked(b"STATE a\nSTEP rw [map_add, mul_one]\n"))
    gate("an empty step scores nothing",
         masked(b"STATE a\nSTEP \n") == "", masked(b"STATE a\nSTEP \n"))
    gate("a step with no trailing newline still counts",
         masked(b"STATE a\nSTEP ring") == "ring",
         masked(b"STATE a\nSTEP ring"))

    args = argparse.Namespace(lr=1.0, warmup=10, min_lr=0.1)
    gate("warmup rises linearly from the first step",
         abs(train_steps.lr_at(0, 100, args) - 0.1) < 1e-9
         and abs(train_steps.lr_at(9, 100, args) - 1.0) < 1e-9,
         (train_steps.lr_at(0, 100, args), train_steps.lr_at(9, 100, args)))
    gate("the schedule is continuous at the warmup boundary",
         abs(train_steps.lr_at(10, 100, args) - 1.0) < 1e-9,
         train_steps.lr_at(10, 100, args))
    gate("the cosine anneals towards the floor and lands near it",
         abs(train_steps.lr_at(99, 100, args) - 0.1) < 1e-3,
         train_steps.lr_at(99, 100, args))
    gate("the schedule decreases after warmup",
         all(train_steps.lr_at(i, 100, args) >= train_steps.lr_at(i + 1, 100, args)
             for i in range(10, 99)))

    print("\nTRAIN-STEPS-TEST-DONE %d/%d" % (TOTAL[0], TOTAL[0]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
