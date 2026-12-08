"""The math corpus: statements in Lean 4 plus their LaTeX renderings.

Every item is a theorem the CORE Lean toolchain can state and prove - no
Mathlib is installed, so the corpus stays in Nat / Bool / Prop / List
basics that ``rfl``, ``simp``, ``decide``, ``omega``, ``rw``, ``exact``
and ``cases`` can reach.

The corpus has two jobs. It is the gold set for ``mathdata.py``'s own
self-check (each gold proof must compile), and it is the task set the
repair loop in ``mathrepair.py`` hands to the byte model. The statement
is also what the model is conditioned on, so it doubles as the prompt.

Run ``python mathdata.py`` to compile every gold proof with the oracle.
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                os.pardir, "prover"))

import leancheck  # noqa: E402

# id, Lean statement (no trailing :=), gold proof, LaTeX statement, topic
ITEMS = [
    dict(id="nat_add_zero",
         statement="theorem add_zero (n : Nat) : n + 0 = n",
         gold="rfl",
         latex=r"For every $n \in \mathbb{N}$: $n + 0 = n$.",
         topic="nat"),
    dict(id="nat_zero_add",
         statement="theorem zero_add (n : Nat) : 0 + n = n",
         gold="Nat.zero_add n",
         latex=r"For every $n \in \mathbb{N}$: $0 + n = n$.",
         topic="nat"),
    dict(id="nat_add_comm",
         statement="theorem add_comm (a b : Nat) : a + b = b + a",
         gold="Nat.add_comm a b",
         latex=r"For all $a, b \in \mathbb{N}$: $a + b = b + a$.",
         topic="nat"),
    dict(id="nat_add_assoc",
         statement="theorem add_assoc (a b c : Nat) : a + b + c = a + (b + c)",
         gold="Nat.add_assoc a b c",
         latex=r"For all $a, b, c \in \mathbb{N}$: $a + b + c = a + (b + c)$.",
         topic="nat"),
    dict(id="nat_two_two",
         statement="theorem two_add_two : 2 + 2 = 4",
         gold="rfl",
         latex=r"$2 + 2 = 4$.",
         topic="nat"),
    dict(id="nat_mul_one",
         statement="theorem mul_one (n : Nat) : n * 1 = n",
         gold="Nat.mul_one n",
         latex=r"For every $n \in \mathbb{N}$: $n \cdot 1 = n$.",
         topic="nat"),
    dict(id="nat_double",
         statement="theorem two_mul_two : 2 * 2 = 4",
         gold="rfl",
         latex=r"$2 \cdot 2 = 4$.",
         topic="nat"),
    dict(id="nat_omega",
         statement="theorem add_one_eq (a b : Nat) (h : a = b) : a + 1 = b + 1",
         gold="by omega",
         latex=r"If $a = b$ then $a + 1 = b + 1$.",
         topic="nat"),
    dict(id="nat_rw",
         statement="theorem add_congr (a b c : Nat) (h : a = b) : a + c = b + c",
         gold="by rw [h]",
         latex=r"If $a = b$ then $a + c = b + c$.",
         topic="nat"),
    dict(id="nat_succ_ne",
         statement="theorem succ_ne_zero (n : Nat) : n + 1 ≠ 0",
         gold="by omega",
         latex=r"For every $n \in \mathbb{N}$: $n + 1 \neq 0$.",
         topic="nat"),
    dict(id="nat_decide",
         statement="theorem lt_five : (3 : Nat) < 5",
         gold="by decide",
         latex=r"$3 < 5$.",
         topic="nat"),
    dict(id="bool_not",
         statement="theorem not_true' : (!true) = false",
         gold="rfl",
         latex=r"$\neg\,\mathsf{true} = \mathsf{false}$.",
         topic="bool"),
    dict(id="prop_and_comm",
         statement="theorem and_comm' (p q : Prop) : p ∧ q → q ∧ p",
         gold="by intro h; exact ⟨h.2, h.1⟩",
         latex=r"For propositions $p, q$: $p \land q \to q \land p$.",
         topic="prop"),
    dict(id="prop_or_comm",
         statement="theorem or_comm' (p q : Prop) : p ∨ q → q ∨ p",
         gold=("by intro h; cases h with "
               "| inl hp => exact Or.inr hp | inr hq => exact Or.inl hq"),
         latex=r"For propositions $p, q$: $p \lor q \to q \lor p$.",
         topic="prop"),
    dict(id="list_nil_len",
         statement="theorem nil_length : ([] : List Nat).length = 0",
         gold="rfl",
         latex=r"The empty list has length $0$.",
         topic="list"),
    dict(id="list_nil_append",
         statement="theorem nil_append (l : List Nat) : [] ++ l = l",
         gold="rfl",
         latex=r"The empty list is a left identity for $++$.",
         topic="list"),
]


def by_id():
    return {item["id"]: item for item in ITEMS}


def prompt_for(item, tight=False):
    """The generation prompt: definitions, then the statement ending where
    the proof goes.

    ``tight`` drops the newline after ``:=`` so the prompt ends exactly where
    a proof in the book begins. Open-book retrieval needs that boundary to
    line up: an 8-gram spanning ``:=\\n`` is a key no proof page contains.
    """
    tail = " :=" if tight else " :=\n"
    return ("-- Lean 4, core only, no Mathlib.\n"
            "%s%s%s" % (item.get("prelude", ""), item["statement"], tail))


def repair_prompt(item, attempt, errors, tight=False):
    """The next-round prompt: statement, the failed attempt, Lean's words.

    ``tight`` matches ``prompt_for`` so a repaired prompt ends on the same
    boundary an open-book index has to meet.
    """
    err = "\n".join("-- " + e for e in errors[:6])
    tail = " :=" if tight else " :=\n"
    return ("-- Lean 4, core only, no Mathlib. A previous attempt did not"
            " compile.\n"
            "-- Statement: %s\n"
            "-- Previous attempt: %s\n"
            "-- Lean said:\n%s\n"
            "%s%s%s" % (item["statement"], attempt.strip(), err,
                        item.get("prelude", ""), item["statement"], tail))


def example_block(example):
    """A worked example placed in front of the task - the copy source.

    This is the branch's hypothesis under test: with a similar proof in
    the prompt, the copy gate can carry it over verbatim even when the
    model has never seen Lean. An empty string means the bare condition.
    """
    if example is None:
        return ""
    return ("-- Example:\n%s := %s\n" % (example["statement"],
                                         example["gold"]))


def candidate_source(item, attempt):
    """Wrap one generated continuation into a Lean file.

    An empty continuation is kept empty on purpose: ``theorem ... := `` with
    nothing after it is a parse error, so a model that emits nothing fails
    honestly instead of inheriting a placeholder proof.
    """
    return "%s%s := %s\n" % (item.get("prelude", ""), item["statement"],
                             attempt.rstrip())


def check_golds(verbose=True):
    """Compile every gold proof; a corpus item that fails is a bug."""
    bad = []
    for item in ITEMS:
        src = candidate_source(item, item["gold"])
        r = leancheck.compile_lean(src)
        if verbose:
            print("%-16s %-6s %s" % (item["id"], "ok" if r["ok"] else "FAIL",
                                     "" if r["ok"] else r["errors"][:1]))
        if not r["ok"]:
            bad.append(item["id"])
    return bad


if __name__ == "__main__":
    bad = check_golds()
    print("MATHDATA-DONE %d/%d gold proofs compile"
          % (len(ITEMS) - len(bad), len(ITEMS)))
    sys.exit(1 if bad else 0)
