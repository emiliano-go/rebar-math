"""Search over proof states, with the ladder demoted to a leaf policy.

The harness could only ever try one tactic and judge the whole proof, so an
induction was not an option it declined - it was not expressible. Three
measurements said the missing thing was never the word or the name: a proof is
several moves, and the compiler is what turns one move into the next problems.

So this searches the graph the compiler already builds:

    node  = a goal state, plus the tactics that reach it
    step  = one tactic applied to the focused goal
    child = whatever Lean answers with, which is why nothing is predicted

The ladder stays in the loop as the leaf policy: every node tries the rungs
first, because they are cheap and they work, and only the nodes they leave open
are expanded. That keeps the measured strength of the old harness and adds the
recursion it lacked.

Branching is the whole risk. A frontier is batched into one compile (the import
is the expensive part, ~2 s warm), nodes are deduplicated by state text, and the
per-node candidate count is capped - a search that drowns in a wide frontier has
learned nothing about proofs, only about budgets.

``rank`` is where a model will go: given a state and its candidate steps, order
them. Without one the order is the candidate list's own, which is the control
arm of every measurement this makes.

Usage:
    python stepsearch.py            # the gate: the odd-numbers declaration
"""

import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import leancheck  # noqa: E402
import steprun  # noqa: E402
import tactics  # noqa: E402

MAX_CANDIDATES = 40
MAX_NODES = 6
MAX_DEPTH = 4
PRELUDE = "import Mathlib\n"
NAT_TYPES = ("Nat", "\u2115")
# A step may be several tactics: rewriting with the induction hypothesis turns
# the goal into arithmetic, and arithmetic is what a closer is for. Leaving the
# pair implicit costs a depth, and the depth budget is what a search runs out of
# first, so the compositions are candidates in their own right.
CLOSERS = ("ring", "omega", "norm_num", "simp")


def fast_ladder():
    """The rungs, minus the ones that are slow to fail on a big state.

    ``grind`` and ``aesop`` are the strongest rungs at a leaf and the most
    expensive at an internal node, where most goals are not closable anyway. A
    search that spends its budget failing them is measuring search breadth
    rather than proof structure.
    """
    return [script for _, script in tactics.LADDER
            if script not in ("grind", "aesop", "nlinarith")]


def target_vars(state):
    """The readable hypotheses that are Nat and appear in the target."""
    tgt = steprun.target_of(state)
    out = []
    for name, ty in steprun.readable_hyps(state):
        if ty.strip() not in NAT_TYPES:
            continue
        if re.search(r"(?<![A-Za-z0-9_'.])%s(?![A-Za-z0-9_'.])"
                     % re.escape(name), tgt):
            out.append(name)
    return out


def candidates(state, names=(), ladder=None):
    """The steps worth trying at one state, most structural first.

    Structural moves come before the rungs because a rung that makes no
    progress tells us nothing, while an induction turns one problem into the
    problems the next step has to solve. Inaccessible hypotheses contribute a
    ``rename_i``: Lean names them with a dagger, those cannot be written in a
    tactic, and renaming is the only way to refer to the induction hypothesis.
    """
    ladder = fast_ladder() if ladder is None else ladder
    out = []
    for var in target_vars(state):
        out.append("induction " + var)
    inacc = steprun.inaccessible_hyps(state)
    if inacc:
        out.append("rename_i " + " ".join("h%d" % i for i in range(len(inacc))))
    out.append("constructor")
    readable = [n for n, _ in steprun.readable_hyps(state)]
    for name in names:
        for hyp in readable:
            out.append("rw [%s, %s]" % (name, hyp))
            for closer in CLOSERS:
                out.append("rw [%s, %s]; %s" % (name, hyp, closer))
        out.append("rw [%s]" % name)
        for closer in CLOSERS:
            out.append("rw [%s]; %s" % (name, closer))
    out.extend(ladder)
    for name in readable:
        out.append("rw [%s]" % name)
        out.append("simp [%s]" % name)
        out.append("exact " + name)
    for name in names:
        out.append("simp [%s]" % name)
        out.append("exact " + name)
    seen, unique = set(), []
    for step in out:
        if step not in seen:
            seen.add(step)
            unique.append(step)
    # Not capped here. Which candidates survive is the one decision a ranker can
    # actually make: an earlier version cut the list first, so a model could only
    # reorder what the heuristic had already kept and never promote a step it
    # liked. The cap belongs to the caller, after the ranking.
    return unique


def path_of(node, step):
    """The tactics that reach ``node`` plus the one under test.

    Only an unfocused goal needs a rotation, so a single-goal prefix stays
    free of noise and the winning path reads like a proof someone wrote.
    """
    extra = ["rotate_left %d" % node["idx"]] if node["idx"] else []
    return list(node["path"]) + extra + [step]


def shortlist(steps, scores=None, top=None):
    """The ranked head, with the ladder appended.

    The ladder is the leaf policy rather than one candidate among many. The first
    rung sits 42 items down a 65-item list, so cutting to the ranked head removed
    every rung: an arm could not do what the ladder does, and the comparison
    between arms measured the cut instead of the ranking. Rungs ride at the
    bottom, so a ranker still decides the order among the shapes.
    """
    top = MAX_CANDIDATES if top is None else top
    kept = steps[:top]
    rungs = [step for step in fast_ladder() if step not in kept]
    out = kept + rungs
    if scores is None:
        return out, None
    return out, list(scores[:len(kept)]) + [0.0] * len(rungs)


def search(statement, names=(), max_depth=MAX_DEPTH, timeout=280,
           project=None, rank=None, prelude=PRELUDE, ns=(), ctx=(),
           prefix=(), max_nodes=MAX_NODES):
    """Breadth-first over states until every goal is closed or the budget ends.

    ``prefix`` is the tactics already applied when the search starts. All of the
    harness until now began at a blank proof of a statement cut out of a file,
    which meant the search had to invent the whole proof or nothing; a proof that
    already got somewhere is the more honest start, and its statement has
    elaborated once already because the prefix ran in it. The prefix stays on the
    path, so a finished proof is the whole proof rather than the last move of one.

    ``rank(state, steps)`` returns one score per candidate, higher meaning more
    promising. It reorders the candidates and, more to the point, it sets each
    child's priority: every candidate goes into the same compile, so a wrong
    order within a node costs nothing, while a wrong *choice of node* spends an
    expansion on a dead branch. That is the budget the scores are for.
    """
    project = project if project is not None else leancheck.default_project()
    t0 = time.time()
    root = steprun.run_steps(
        [{"tag": "root", "statement": statement, "path": list(prefix),
          "step": "skip", "ns": ns, "ctx": ctx}],
        project=project, timeout=timeout, prelude=prelude)
    compiles, cases_run = 1, 1
    root_case = root["cases"][0]
    if root_case["error"]:
        return {"solved": False, "reason": "the statement does not elaborate: "
                + root_case["error"], "compiles": compiles, "nodes": 0,
                "steps": [], "seconds": round(time.time() - t0, 1)}
    nodes = [{"path": tuple(prefix), "idx": i, "state": g,
              "goals": len(root_case["goals"])}
             for i, g in enumerate(root_case["goals"])]
    trace = []
    for depth in range(1, max_depth + 1):
        if not nodes:
            break
        batch, plan = [], []
        for k, node in enumerate(nodes):
            steps = candidates(node["state"], names)
            scores = rank(node["state"], steps) if rank is not None else None
            if scores is not None:
                order = sorted(range(len(steps)), key=lambda i: -scores[i])
                steps = [steps[i] for i in order]
                scores = [scores[i] for i in order]
            steps, scores = shortlist(steps, scores)
            for j, step in enumerate(steps):
                tag = "d%dn%dj%d" % (depth, k, j)
                batch.append({"tag": tag, "statement": statement,
                              "path": path_of(node, step)[:-1], "step": step,
                              "ns": ns, "ctx": ctx})
                plan.append((tag, node, step,
                             scores[j] if scores is not None else 0.0))
        res = steprun.run_steps(batch, project=project, timeout=timeout,
                                prelude=prelude)
        compiles += 1
        cases_run += len(batch)
        rows = {row["tag"]: row for row in res["cases"]}
        # Deduplicated within a depth, not across the search. A proof path is a
        # single tactic list, so closing one case and then the other means
        # revisiting a state already reached by a longer prefix: a global seen
        # set forbids precisely the interleaving that finishes a two-case proof.
        nxt, seen = [], set()
        for tag, node, step, prio in plan:
            row = rows[tag]
            path = path_of(node, step)
            if row["closed"]:
                trace.append({"depth": depth, "step": step, "closed": True})
                return {"solved": True, "steps": path, "compiles": compiles,
                        "nodes": len(nodes), "cases": cases_run, "depth": depth,
                        "seconds": round(time.time() - t0, 1)}
            if row["error"]:
                continue
            # A structural step is worth keeping even when it leaves more goals:
            # an induction replaces one problem with the two the recursion is
            # for, so goal count alone would rank it as the worst move made.
            head = step.split()[0].rstrip(";")
            structural = head in ("induction", "cases", "rename_i",
                                  "constructor")
            # Nothing else earns a child without closing a goal outright. A
            # step that rewrites the goal into an equivalent form leaves the
            # same number of problems to solve and a different sentence to read
            # - which is how a frontier fills with near-duplicates of one goal
            # and the node budget goes to prettier spelling instead of progress.
            if not structural and len(row["goals"]) >= node["goals"]:
                continue
            for i, goal in enumerate(row["goals"]):
                key = " ".join(goal.split())
                if key in seen:
                    continue
                seen.add(key)
                nxt.append({"path": tuple(path), "idx": i, "state": goal,
                            "goals": len(row["goals"]), "priority": prio,
                            "score": (len(row["goals"]), 0 if structural else 1,
                                      len(path))})
        # Child priority first: a state reached by the step the model liked is
        # worth expanding before one reached by a step it did not. Where no
        # ranker spoke, every priority is 0.0 and the heuristic decides, which
        # is the control arm of the comparison this exists to make.
        nxt.sort(key=lambda n: (-n["priority"], n["score"]))
        nodes = nxt[:max_nodes]
        trace.append({"depth": depth, "expanded": len(nxt),
                      "kept": len(nodes),
                      "nodes": [{"idx": n["idx"], "path": list(n["path"]),
                                 "goal": " ".join(n["state"].split())[:40]}
                                for n in nodes]})
    return {"solved": False, "steps": [], "compiles": compiles,
            "nodes": len(nodes), "cases": cases_run, "depth": max_depth,
            "trace": trace, "seconds": round(time.time() - t0, 1)}


def verify(statement, steps, project=None, timeout=280, prelude=PRELUDE,
           ns=(), ctx=()):
    """Compile the found path as a real proof, which is the only proof."""
    body = []
    for step in steps:
        body.extend("  " + line for line in step.splitlines())
    head = "".join("namespace %s\n" % name for name in ns)
    tail = "".join("end %s\n" % name for name in reversed(ns))
    # Renamed, exactly as the probe renames it. A bench declaration is usually a
    # Mathlib lemma restated; compiling it under its own name collides with the
    # import and the failure reads as a bad proof rather than a bad harness.
    decl = steprun.rename(steprun.bare_statement(statement), "claim_verified")
    # The context and the namespaces travel with the statement here for the same
    # reason they do in a probe: without them the proof is checked against a
    # statement that only looks the same.
    ctx_block = "section\n" + "".join(line + "\n" for line in ctx)
    src = (prelude + ctx_block + head + decl + " := by\n"
           + "\n".join(body) + "\n" + tail + "end\n")
    res = leancheck.compile_lean(
        src, project=project if project is not None
        else leancheck.default_project(), timeout=timeout)
    return {"ok": res["ok"], "errors": res["errors"][:3], "src": src,
            "seconds": round(res["seconds"], 1)}


def main():
    statement = steprun.ODD_NUMBERS
    named = search(statement, names=["Finset.sum_range_succ"])
    print("with the name : solved=%s depth=%s compiles=%d cases=%d %.1fs"
          % (named["solved"], named.get("depth"), named["compiles"],
             named.get("cases", 0), named["seconds"]))
    if named["solved"]:
        for i, step in enumerate(named["steps"]):
            print("   %d. %s" % (i + 1, step))
        check = verify(statement, named["steps"])
        print("verifies as a real proof:", check["ok"], check["errors"][:1])
    control = search(statement, names=[])
    print("without it    : solved=%s depth=%s compiles=%d cases=%d %.1fs"
          % (control["solved"], control.get("depth"), control["compiles"],
             control.get("cases", 0), control["seconds"]))
    if control.get("reason"):
        print("   reason:", control["reason"])
    print("STEPSEARCH-DONE")
    return 0


if __name__ == "__main__":
    sys.exit(main())
