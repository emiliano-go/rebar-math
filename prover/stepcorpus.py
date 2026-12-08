"""Close a real proof from where it already got to.

Every bench this branch has measured rests on statements cut out of a file
without the context they were written in, and the last measurement showed what
that costs: with ``autoImplicit`` on, Lean bound the free names to whatever it
liked, so the probe graded a theorem nobody wrote, and one of the four
"closures" was a closure of that.

A replayed declaration carries no such doubt. Its proof ran inside it, so its
statement elaborates, its context is the one the file gave it, and the steps
that close it are known. That makes two numbers possible, and both are needed:

    fidelity  the prefix and the true last step still close the goal
    search    the search closes it without being told what that step was

Fidelity is what admits a row. A harness that cannot replay a proof it took the
proof from has no business reporting what a search does with one.

The stratum is the last state of each proof. It is where the choice matters and
where the leaf policy is unambiguous: a proof whose final move is a rung is the
case where the ladder and the recursion are the same object, and one whose final
move is a named rewrite is the case where they are not.

Usage:
    python prover/stepcorpus.py --limit 10
"""

import argparse
import json
import os
import sys
import time
from pathlib import Path

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "corpus"))

import leancheck  # noqa: E402
import steprun  # noqa: E402
import stepsearch  # noqa: E402


def rows(root, files=None, limit=0, min_steps=2, max_steps=0):
    """One row per replayed declaration: the state before its last step.

    ``min_steps`` is two because a one-step proof has no state to search from -
    the corpus builder's own floor of three is about having a boundary at all,
    and this one is about having a prefix.

    The builder is imported here rather than at the top because it carries the
    model stack with it (``torch`` through the corpus writer), and the search
    side of this repository has no reason to import a training framework in
    order to replay a proof.
    """
    import proofsteps

    root = Path(os.path.expanduser(root))
    made = 0
    for path in sorted(root.rglob("*.lean")):
        if files and not any(name in str(path) for name in files):
            continue
        for decl in proofsteps.declarations(path):
            steps = decl["steps"][:proofsteps.MAX_PROBES]
            if len(steps) < min_steps:
                continue
            if max_steps and len(steps) > max_steps:
                continue
            yield {"name": decl["name"], "file": str(path),
                   "statement": decl["sig"], "ns": list(decl["ns"]),
                   "ctx": list(decl["ctx"]), "prefix": steps[:-1],
                   "last": steps[-1], "steps": len(steps)}
            made += 1
            if limit and made >= limit:
                return


def replay(row, project=None, timeout=180, prelude=None):
    """The last step applied to the prefix, which must close the goal.

    This is the admission test. The proof this row came from ended with this
    step, so if it does not close here the reconstruction lost something - the
    context, the namespace, a mis-split step - and the row would record the
    harness's loss as the search's failure.
    """
    res = steprun.run_steps(
        [{"tag": "p", "statement": row["statement"], "path": row["prefix"],
          "step": row["last"], "ns": row["ns"], "ctx": row["ctx"]}],
        project=project, timeout=timeout,
        prelude=prelude or steprun.DEFAULT_PRELUDE)
    case = res["cases"][0]
    return {"closed": bool(case["closed"]), "error": case["error"],
            "seconds": res["seconds"], "raw": res.get("raw_head", "")}


def attempt(row, project=None, timeout=180, depth=2, rank=None,
            max_nodes=stepsearch.MAX_NODES, prelude=None):
    """The search from the prefix, which is not told what the last step was."""
    return stepsearch.search(
        row["statement"], prefix=row["prefix"], ns=row["ns"], ctx=row["ctx"],
        max_depth=depth, timeout=timeout, project=project, rank=rank,
        max_nodes=max_nodes, prelude=prelude or steprun.DEFAULT_PRELUDE)


def offered(row, project=None, timeout=180, prelude=None):
    """Whether the true last step is among the candidates at the goal.

    A search that never sees the step cannot close the goal, and reporting that
    as a failure of the ranking would be wrong twice over: the ranking had no
    say, and the gap is in what the candidate generator will write - a named
    rewrite needs a name, and no ranker invents one. This is the ceiling every
    closure number in this file is bounded by.
    """
    res = steprun.run_steps(
        [{"tag": "r", "statement": row["statement"], "path": list(row["prefix"]),
          "step": "skip", "ns": row["ns"], "ctx": row["ctx"]}],
        project=project, timeout=timeout,
        prelude=prelude or steprun.DEFAULT_PRELUDE)
    case = res["cases"][0]
    goals = case["goals"]
    if not goals:
        return {"goals": 0, "offered": False, "error": case["error"]}
    return {"goals": len(goals),
            "offered": any(row["last"] in stepsearch.candidates(goal)
                           for goal in goals),
            "error": case["error"]}


def ranker(kind, ckpt=None):
    """The arm the search runs with, or nothing for the control.

    ``pmi`` is the score the last round found was the only one that carried
    information: the step's likely bytes after the state, minus the same step's
    bytes with no state at all, which takes out the part of the score that is
    just how much the step looks like Mathlib.
    """
    if kind in (None, "", "none"):
        return None
    import steprank

    base = steprank.step_ranker(ckpt)
    if kind == "pmi":
        import stepchoice

        return stepchoice.conditioned(base)
    return base


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--root", default=os.path.expanduser("~/mathlib4/Mathlib"))
    ap.add_argument("--files", nargs="*", default=None,
                    help="only files whose path contains one of these")
    ap.add_argument("--limit", type=int, default=10)
    ap.add_argument("--max-steps", type=int, default=0,
                    help="skip proofs longer than this")
    ap.add_argument("--depth", type=int, default=2)
    ap.add_argument("--timeout", type=float, default=180)
    ap.add_argument("--project", default=None)
    ap.add_argument("--rank", default="none", choices=["none", "raw", "pmi"])
    ap.add_argument("--ckpt", default=None)
    ap.add_argument("--implicit", action="store_true",
                    help="let Lean bind the free names, as it did before")
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    project = a.project or leancheck.default_project()
    prelude = "import Mathlib\n" if a.implicit else steprun.DEFAULT_PRELUDE
    rank = ranker(a.rank, a.ckpt)
    t0 = time.time()
    got = []
    for row in rows(a.root, a.files, a.limit, max_steps=a.max_steps):
        line = "%-34s steps=%d " % (row["name"][:34], row["steps"])
        rep = replay(row, project=project, timeout=a.timeout, prelude=prelude)
        out = dict(row, replay=rep)
        out["rung"] = row["last"] in stepsearch.fast_ladder()
        line += "replay=%-5s " % ("ok" if rep["closed"] else "LOST")
        if not rep["closed"]:
            line += "err=%s" % (rep["error"] or "")[:70]
            out["search"] = None
            out["offered"] = None
        else:
            off = offered(row, project=project, timeout=a.timeout,
                          prelude=prelude)
            out["offered"] = off
            res = attempt(row, project=project, timeout=a.timeout,
                          depth=a.depth, rank=rank, prelude=prelude)
            out["search"] = {k: res.get(k) for k in
                             ("solved", "depth", "compiles", "seconds",
                              "reason", "steps", "cases")}
            line += "offered=%-5s " % ("yes" if off["offered"] else "no")
            line += "search=%-5s" % ("closed" if res["solved"] else "open")
            if res["solved"]:
                found = res["steps"][-1]
                line += " same_step=%s" % ("yes" if found == row["last"]
                                          else "no")
            else:
                line += " (%.0fs)" % res["seconds"]
                if res.get("reason"):
                    line += " " + res["reason"][:40]
        print(line)
        sys.stdout.flush()
        got.append(out)
    if a.out:
        with open(a.out, "w", encoding="utf-8") as fh:
            for out in got:
                fh.write(json.dumps(out) + "\n")
    usable = [r for r in got if r["replay"]["closed"]]
    rungs = [r for r in usable if r["rung"]]
    reachable = [r for r in usable if (r["offered"] or {}).get("offered")]
    solved = [r for r in usable if (r["search"] or {}).get("solved")]
    same = [r for r in solved if r["search"]["steps"][-1] == r["last"]]
    compiles = sum((r["search"] or {}).get("compiles", 0) for r in usable)
    print("\nrows %d  replay %d  rung %d  offered %d  search %d  same step %d"
          % (len(got), len(usable), len(rungs), len(reachable), len(solved),
             len(same)))
    print("arm %s  compiles %.1f/row  %.0fs"
          % (a.rank, compiles / max(1, len(usable)), time.time() - t0))
    print("STEPCORPUS-DONE")
    return 0


if __name__ == "__main__":
    sys.exit(main())
