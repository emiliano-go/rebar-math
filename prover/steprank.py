"""Score candidate steps with the byte model.

The search compiles a whole frontier per expansion, so an extra candidate costs
nothing at the compile. What it does cost is a *node*: only a few states get
expanded, and depth is the budget that runs out first. So the useful thing a
model can do here is not "write the proof" but "say which state is worth
expanding, and which move at it is worth trying first". That is a ranking
question, and it is the question this file answers.

The model is the one the branch already has: 3M parameters, trained to answer
``GOAL <state>`` with a single rung word. Two ways to point it at a step, and
only one of them is honest about what it learned:

``rung``   its own trained question, scored over the ten rung words. Measured
           before and it does not discriminate: the model learned two words,
           ``SIMP`` 77% and ``GRIND`` 23%, so on any state the answer is one of
           those two and the ordering of the rest does not move. A ranker whose
           output does not depend on its input is not a ranker.
``step``   the model as a plain byte language model: the log-probability of the
           step *text* after the state. Every candidate is comparable this way,
           structural moves included, and no part of the model was trained for
           it - which is exactly what the bench has to be told before it is
           allowed to believe a win.

Only one ranker is built, and two checkpoints drive it. With no checkpoint it is
the branch's rung model used as a plain byte language model, which is the
zero-shot baseline. With ``--ckpt`` from ``training/train_steps.py`` it is a
model trained on exactly this question. The bench reports the two arms apart,
because a ranker that was never asked the question is not evidence about it.

The prompt is the one the corpus is written in: ``STATE <state>``, a newline,
``STEP ``, and then the step text. It is cut to the model's attention from the
*front* - a state is a list of hypotheses and then the thing to prove, and a
step answers the thing to prove, so dropping the first hypotheses keeps the
question in view.

Usage:
    python steprank.py        # the state a step is asked about, scored
"""

import os
import sys

import torch

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "corpus"))
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))

from core import load_model  # noqa: E402
from rebar_paths import ckpt as default_ckpt  # noqa: E402

#: Bytes of state the model is asked about. Its attention is short, and a state
#: with two hypotheses is already longer than the window, so the cut is made
#: deliberate rather than incidental.
WINDOW = 112


def prompt_of(state, window=WINDOW):
    """The prompt for one state, in the format the step corpus is written in."""
    flat = " ".join(state.split())
    return ("STATE %s\nSTEP " % flat[-window:]).encode("utf-8")


def score_text(model, prompt, text, dev=None):
    """The model's mean log-probability per byte of ``text`` after ``prompt``.

    The mean rather than the sum: a sum prefers a short step to a long one for
    being short, and the candidates differ in length by an order of magnitude
    (``ring`` against ``rw [Finset.sum_range_succ, h1]; ring``). Neither is a
    great scoring function, but one of them is at least not measuring length.
    """
    ids = list(prompt) + list(text.encode("utf-8"))
    t = torch.tensor(ids, dtype=torch.long,
                     device=dev or next(model.parameters()).device)
    with torch.no_grad():
        logp, _ = model.forward_mixed(t[None], ids_cpu=t, byte_index=None)
    row = logp[0]
    total = sum(float(row[k - 1, ids[k]]) for k in range(len(prompt), len(ids)))
    return total / max(1, len(ids) - len(prompt))


def step_ranker(ckpt=None, window=WINDOW):
    """A ``rank(state, steps) -> [score]`` over step text, higher is likelier."""
    model, _ = load_model(ckpt or default_ckpt())
    dev = next(model.parameters()).device

    def rank(state, steps):
        prompt = prompt_of(state, window)
        return [score_text(model, prompt, step, dev) for step in steps]

    return rank


def main():
    import argparse

    import steprun

    ap = argparse.ArgumentParser()
    ap.add_argument("--ckpt", default=None, help="a trained step checkpoint")
    a = ap.parse_args()
    state = ("case succ\nn\u271d : \u2115\n"
             "a\u271d : \u2211 k \u2208 Finset.range n\u271d, (2 * k + 1) "
             "= n\u271d ^ 2\n"
             "\u22a2 \u2211 k \u2208 Finset.range (n\u271d + 1), "
             "(2 * k + 1) = (n\u271d + 1) ^ 2")
    steps = ["simp", "ring", "induction n", "rename_i h0 h1",
             "rw [Finset.sum_range_succ, h1]; ring", "grind"]
    rank = step_ranker(a.ckpt)
    scores = rank(state, steps)
    for score, step in sorted(zip(scores, steps), reverse=True):
        print("%7.3f  %s" % (score, step))
    print("prompt: %r" % prompt_of(state)[:60])
    print("STEPRANK-DONE %d scored" % len(scores))


if __name__ == "__main__":
    main()
