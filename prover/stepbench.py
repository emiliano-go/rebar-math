"""Measure the step search on the bench the rung measurement left behind.

The bench is an artifact, not a rebuild: ``research/results/rungpick/results.jsonl``
holds 320 held-out declarations with the fixed ladder's cost already recorded
for each. Rebuilding it would spend twenty minutes to learn what that file
already says, and would let the two arms be measured on different declarations
than the baseline they are compared to.

Two strata, and the second is the one that matters:

    all       the 320 held-out declarations. The ladder closes 301 of them at
              mean cost 1.04, which is what a search has to not lose.
    residue   the 27 the first rung does not close. Nineteen of those no rung
              closes at all, so a closure there is a proof the old harness
              could not write at *any* cost rather than a cheaper one.

The comparison is closure first and cost second, and the two are reported
apart: a search that closes a declaration the ladder already closed in one
call has saved nothing, and calling that a win is how a benchmark lies.

Arms
    search   no ranker. The candidate list's own order decides, node priority
             falls back to the heuristic. This is the control.
    model    the byte model scoring step text (``steprank``); its score orders
             the candidates and sets each child's priority.

Names come from the retriever the branch already measured, because a step that
needs a lemma name needs one from somewhere, and inventing names for the search
but not for the ladder would compare two different problems.

Usage:
    python stepbench.py --which residue --arm search
    python stepbench.py --which residue --arm model --out research/results/stepbench
"""

import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "corpus"))
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))

import leancheck  # noqa: E402
import premise  # noqa: E402
import rungpick  # noqa: E402
import stepsearch  # noqa: E402

BENCH = os.path.join(HERE, os.pardir, "research", "results", "rungpick",
                     "results.jsonl")
DEFAULT_OUT = os.path.join(HERE, os.pardir, "research", "results", "stepbench")
#: The ladder's own budget, so a rung that needs heartbeats gets them here too.
PRELUDE = "import Mathlib\nset_option maxHeartbeats 4000\n"


def load_items(path, which):
    """The bench rows, and the stratum named."""
    rows = [json.loads(line) for line in open(path, encoding="utf-8")]
    if which == "residue":
        rows = [r for r in rows if (r.get("ladder_cost") or 99) >= 2]
    elif which == "open":
        rows = [r for r in rows if not r.get("ladder_cost")]
    return rows


def statement_of(item):
    """The declaration as Lean would see it, without what decorated it."""
    sig = rungpick.ATTR_RE.sub("", item["sig"])
    return rungpick.MOD_RE.sub("", sig)


def names_for(data, item, top):
    """The retrieved lemma names a step may rewrite with."""
    if data is None or top <= 0:
        return []
    return [row["name"] for row in
            premise.retrieve(data, statement_of(item), top=top)]


def arm_ranker(arm):
    if arm == "model":
        import steprank
        return steprank.step_ranker()
    return None


def run(items, arm, depth, nodes, timeout, top, project, progress=True):
    rank = arm_ranker(arm)
    data = premise.load() if top > 0 else None
    rows = []
    t_all = time.time()
    for k, item in enumerate(items):
        statement = statement_of(item)
        names = names_for(data, item, top)
        t0 = time.time()
        res = stepsearch.search(
            statement, names=names, max_depth=depth, timeout=timeout,
            project=project, rank=rank, prelude=PRELUDE,
            ns=item.get("ns") or (), max_nodes=nodes)
        row = {"i": item["i"], "name": item["name"], "file": item["file"],
               "ladder_cost": item.get("ladder_cost"),
               "closed": bool(res["solved"]), "depth": res.get("depth"),
               "compiles": res.get("compiles"), "cases": res.get("cases"),
               "steps": res.get("steps") or [],
               "reason": res.get("reason"),
               "expanded": (res.get("trace") or [{}])[0].get("expanded")
               if res.get("trace") else None,
               "verified": None,
               "seconds": round(time.time() - t0, 1)}
        if res["solved"]:
            # A probe that leaves no goals has closed the theorem, but the only
            # proof is the one that compiles as a proof. Anything else is a
            # search that talked itself into a state.
            chk = stepsearch.verify(statement, row["steps"],
                                    project=project, timeout=timeout,
                                    prelude=PRELUDE, ns=item.get("ns") or ())
            row["verified"] = bool(chk["ok"])
            row["verify_errors"] = chk["errors"] if not chk["ok"] else []
        rows.append(row)
        if progress:
            print("ITEM %3d/%d %-28s ladder=%s closed=%s verified=%s "
                  "compiles=%s %.0fs"
                  % (k + 1, len(items), item["name"][:28],
                     row["ladder_cost"], row["closed"], row["verified"],
                     row["compiles"], row["seconds"]), flush=True)
    return rows, round(time.time() - t_all, 1)


def summarise(rows, arm, which, seconds):
    """Closures split by what the ladder could already do."""
    closed = [r for r in rows if r["closed"]]
    newly = [r for r in closed if not r["ladder_cost"]]
    cheaper = [r for r in closed
               if r["ladder_cost"] and r["compiles"]
               and r["compiles"] < r["ladder_cost"]]
    same = [r for r in closed
            if r["ladder_cost"] and r["compiles"] == r["ladder_cost"]]
    costlier = [r for r in closed
                if r["ladder_cost"] and r["compiles"]
                and r["compiles"] > r["ladder_cost"]]
    verified = [r for r in closed if r["verified"]]
    compiles = sum(r["compiles"] or 0 for r in rows)
    # A statement that does not elaborate is an input defect, not a miss: the
    # search was never given a problem. Counting those as failures would make
    # the search look worse than it is and hide a corpus bug behind a rate.
    no_elab = [r for r in rows if r.get("reason")]
    return {
        "arm": arm, "which": which, "n": len(rows),
        "no_elab": len(no_elab),
        "open_for_search": len(rows) - len(no_elab),
        "closed": len(closed), "verified": len(verified),
        "closed_ladder_could_not": len(newly),
        "cheaper_than_ladder": len(cheaper),
        "same_cost": len(same), "costlier": len(costlier),
        "compiles": compiles,
        "compiles_mean": round(compiles / max(1, len(rows)), 2),
        "seconds": seconds,
        "newly_closed": [{"name": r["name"], "steps": r["steps"],
                          "compiles": r["compiles"]} for r in newly],
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--items", default=BENCH)
    ap.add_argument("--which", default="residue",
                    choices=("residue", "open", "all"))
    ap.add_argument("--arm", default="search", choices=("search", "model"))
    ap.add_argument("--limit", type=int, default=0, help="0 means all of them")
    ap.add_argument("--depth", type=int, default=stepsearch.MAX_DEPTH)
    ap.add_argument("--nodes", type=int, default=stepsearch.MAX_NODES)
    ap.add_argument("--top", type=int, default=5,
                    help="retrieved names offered as steps; 0 disables")
    ap.add_argument("--timeout", type=int, default=300)
    ap.add_argument("--project", default=None)
    ap.add_argument("--out", default=DEFAULT_OUT)
    a = ap.parse_args()

    project = a.project or leancheck.default_project()
    items = load_items(a.items, a.which)
    if a.limit:
        items = items[:a.limit]
    os.makedirs(a.out, exist_ok=True)
    print("BENCH which=%s arm=%s n=%d depth=%d nodes=%d top=%d project=%s"
          % (a.which, a.arm, len(items), a.depth, a.nodes, a.top, project),
          flush=True)

    rows, seconds = run(items, a.arm, a.depth, a.nodes, a.timeout, a.top,
                        project)
    summary = summarise(rows, a.arm, a.which, seconds)
    name = "%s-%s.jsonl" % (a.which, a.arm)
    with open(os.path.join(a.out, name), "w", encoding="utf-8") as fh:
        for row in rows:
            fh.write(json.dumps(row, ensure_ascii=False) + "\n")
    with open(os.path.join(a.out, "%s-%s.summary.json" % (a.which, a.arm)),
              "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2)

    print("SUMMARY closed=%d/%d (open for search %d, no-elab %d) verified=%d "
          "newly=%d cheaper=%d same=%d costlier=%d compiles=%d (%.2f/decl) %.0fs"
          % (summary["closed"], summary["n"], summary["open_for_search"],
             summary["no_elab"], summary["verified"],
             summary["closed_ladder_could_not"], summary["cheaper_than_ladder"],
             summary["same_cost"], summary["costlier"], summary["compiles"],
             summary["compiles_mean"], summary["seconds"]), flush=True)
    for row in summary["newly_closed"]:
        print("  NEW %s  %s" % (row["name"], " / ".join(row["steps"])),
              flush=True)
    print("STEPBENCH-DONE %s" % json.dumps(
        {k: v for k, v in summary.items() if k != "newly_closed"}))


if __name__ == "__main__":
    main()
