"""Gates for the corpus bench.

The bench itself needs Mathlib and a corpus, so the gates here cover the parts
that do not: that the module is usable without the training stack, that the arm
is off unless asked for, and that an attempt hands the search the prefix and the
context the row was written in. The last two are the ones that were wrong in the
round that built this, and both were wrong silently.
"""

import inspect
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import stepcorpus as sc  # noqa: E402
import steprun  # noqa: E402
import stepsearch  # noqa: E402

FAILS = []
TOTAL = [0]


def gate(name, ok, detail=""):
    print("%s %s %s" % ("PASS" if ok else "FAIL", name, detail))
    TOTAL[0] += 1
    if not ok:
        FAILS.append(name)


ROW = {"name": "t", "statement": "theorem t (n : Nat) : n + 0 = n",
       "ns": ["Foo"], "ctx": ["variable (n : Nat)"],
       "prefix": ["intro"], "last": "simp", "file": "F.lean", "steps": 2}


def main():
    gate("the bench is usable without the training stack",
         "torch" not in sys.modules and "proofsteps" not in sys.modules)
    gate("the search takes a prefix to start from",
         "prefix" in inspect.signature(stepsearch.search).parameters)
    gate("the search takes the context a declaration stood in",
         "ctx" in inspect.signature(stepsearch.search).parameters)
    gate("the verification takes the context too",
         "ctx" in inspect.signature(stepsearch.verify).parameters)
    gate("the arm is off unless one is asked for",
         sc.ranker("none") is None and sc.ranker("") is None)

    captured = {}
    real = stepsearch.search

    def spy(statement, **kw):
        captured.clear()
        captured.update(kw)
        return {"solved": False}

    stepsearch.search = spy
    try:
        sc.attempt(ROW)
    finally:
        stepsearch.search = real
    gate("an attempt starts the search from the prefix",
         captured.get("prefix") == ["intro"], captured.get("prefix"))
    gate("an attempt carries the declaration's context",
         captured.get("ctx") == ["variable (n : Nat)"], captured.get("ctx"))
    gate("an attempt carries the namespaces",
         captured.get("ns") == ["Foo"], captured.get("ns"))

    # The batching bug this round fixed: a candidate without its context was
    # compiled as a statement with the free names bound by the elaborator, so a
    # step that closes on its own read as a failed step in a frontier.
    src, spans, _ = steprun.build_file(
        [{"tag": "a", "statement": "theorem claim (n : Nat) : n + 0 = n",
          "path": [], "step": "simp", "ctx": ["variable (n : Nat)"]}])
    lo, hi = spans["a"]
    body = "\n".join(src.splitlines()[lo - 1:hi])
    gate("a case's context is inside its own section",
         body.index("section") < body.index("variable")
         < body.index("theorem"))

    lines = src.splitlines()
    gate("the step is a line, so its own lines keep their indentation",
         any(ln.strip() == "STEPLOG \"a\" [skip]" for ln in lines))
    gate("the log runs after the step, not inside it",
         body.index("simp") < body.index("STEPLOG"))

    print("\nSTEPCORPUS-TEST-DONE %d/%d" % (TOTAL[0] - len(FAILS), TOTAL[0]))
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
