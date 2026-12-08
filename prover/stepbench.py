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
#: ``autoImplicit`` is off because a declaration cut out of its section has free
#: names that Lean will otherwise bind *itself*, to defaults: the probe of
#: ``Periodic.sub_eq'`` elaborated with ``f : ℤ → β`` where the declaration means
#: ``f : α → β``, so the bench was grading a different theorem and calling the
#: statement fine. With the option off, a statement that needs its context fails
#: and is counted instead of measured.
PRELUDE = ("import Mathlib\nset_option maxHeartbeats 4000\n"
           "set_option autoImplicit false\n")


def load_rows(path):
    return [json.loads(line) for line in open(path, encoding="utf-8")]


def stratum(rows, which):
    """The subset named, by the cost the rows currently carry."""
    if which == "residue":
        return [r for r in rows if (r.get("ladder_cost") or 99) >= 2]
    if which == "open":
        return [r for r in rows if not r.get("ladder_cost")]
    return list(rows)


def load_items(path, which):
    """The bench rows, and the stratum named."""
    return stratum(load_rows(path), which)


def apply_ladder(path, rows):
    """Drop what never elaborated and replace the cost with the re-measured one.

    The artifact's cost cannot be taken on trust: its attribution charged an
    error to the declaration above the failing one, so a statement that never
    elaborated could be recorded as closed by a rung it never reached. Once
    re-measured, an item the ladder never closed keeps ``None`` and an item that
    does not elaborate is gone.
    """
    cal = json.load(open(path, encoding="utf-8"))
    cost = {int(k): v for k, v in cal["cost"].items()}
    broken = set(cal.get("no_elab_names") or ())
    out = []
    for item in rows:
        if item["name"] in broken:
            continue
        row = dict(item)
        row["ladder_cost"] = cost.get(item["i"])
        row["artifact_cost"] = item.get("ladder_cost")
        out.append(row)
    return out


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


#: Diagnostics that mean the *statement* is not a well-formed problem: a missing
#: variable from the enclosing section, a typeclass nobody supplied, a token that
#: does not parse. They are not the same as a proof failing, and a bench that
#: cannot tell them apart grades the search on problems it was never given.
STMT_ERRORS = (
    "failed to synthesize", "unknown identifier", "unknown constant",
    "unknown namespace", "unexpected token", "expected token",
    "Function expected at", "Application type mismatch",
    "unexpected syntax", "invalid pattern", "unknown free variable",
    "\u271d",  # a dagger name leaked out of its declaration
)


def statement_level(msg):
    """Whether a diagnostic is about the statement rather than about a proof."""
    return any(part in msg for part in STMT_ERRORS)


def compile_decls(items, proof_of, project, timeout=900, prelude=PRELUDE):
    """Every statement with the given proof, one compile, errors by span.

    Attribution is by *span*: an error is charged to the declaration whose lines
    contain it, and one that lands outside every span is charged to nobody. The
    rung artifact attributed an error to the nearest declaration *above* it,
    which hands a failing neighbour's error to the declaration before it - so a
    declaration that never elaborated could be recorded as closed and its cost
    enters every later comparison.
    """
    import steprun

    lines = prelude.rstrip().splitlines()
    spans = {}
    for k, item in enumerate(items):
        namespaces = list(item.get("ns") or ())
        start = len(lines) + 1
        lines.extend("namespace %s" % name for name in namespaces)
        decl = steprun.rename(steprun.bare_statement(statement_of(item)),
                              "check_%d" % k)
        decl_lines = decl.splitlines()
        decl_lines[-1] += " := by " + proof_of(k, item)
        lines.extend(decl_lines)
        # The span stops at the declaration's own last line. Including the
        # closing ``end`` lines gave the next item's error a home inside this
        # item's span, so a broken declaration was blamed on its neighbour and
        # the broken one read clean - the count stayed plausible and every name
        # in it was wrong.
        end_of_decl = len(lines)
        lines.extend("end %s" % name for name in reversed(namespaces))
        spans[k] = (start, end_of_decl)
    res = leancheck.compile_lean("\n".join(lines) + "\n", project=project,
                                 timeout=timeout)
    bad = {}
    for line in res["raw"].splitlines():
        m = steprun.ERROR_RE.match(line.strip())
        if not m:
            continue
        at = int(m.group("line"))
        for k, (lo, hi) in spans.items():
            if lo <= at <= hi:
                bad.setdefault(k, []).append(m.group("msg")[:120])
                break
    return {"bad": bad, "seconds": round(res["seconds"], 1),
            "raw_head": res["raw"][:200]}


def census(items, project, timeout=900):
    """Which statements elaborate at all, in one compile for all of them.

    The corpus cuts a declaration out of its file, and a declaration that leaned
    on a ``variable`` or a section instance comes back unable to stand alone.
    ``trivial`` is the proof: the question is whether the statement parses and
    typechecks, and ``unsolved goals`` is the expected answer to it.
    """
    got = compile_decls(items, lambda k, it: "trivial", project, timeout)
    broken = {}
    for k, messages in got["bad"].items():
        hit = [m for m in messages if statement_level(m)]
        if hit:
            broken[k] = hit[0]
    return {"n": len(items), "no_elab": len(broken), "broken": broken,
            "seconds": got["seconds"]}


def ladder_costs(items, project, timeout=900, order=None):
    """The fixed ladder's cost per item, re-measured with span attribution.

    Same order, same tactics, same one-file-per-rung shape as the artifact; only
    the attribution differs, which is the point. Cost is the position of the
    first rung that closes the declaration, so it is the same currency the
    artifact reports.
    """
    import rungpairs

    order = list(order or rungpick.ORDER)
    cost, seconds, remaining = {}, {}, list(range(len(items)))
    for pos, rung in enumerate(order, 1):
        if not remaining:
            break
        subset = [items[k] for k in remaining]
        tactic = rungpairs.RUNGS[rung]
        got = compile_decls(subset, lambda k, it, t=tactic: t, project, timeout)
        for j, k in enumerate(remaining):
            if j not in got["bad"]:
                cost[k] = pos
        seconds[rung] = got["seconds"]
        remaining = [k for k in remaining if k not in cost]
    return {"cost": cost, "seconds": seconds, "order": order}


def arm_ranker(arm, ckpt=None):
    """The ranker an arm uses, or None for the unranked control.

    ``model`` without a checkpoint is the zero-shot baseline: the rung model
    asked a question it was never trained for. ``model --ckpt`` is the step
    model, and the two are separate arms on purpose - a trained ranker and an
    untrained one answer different questions.
    """
    if arm == "model":
        import steprank
        return steprank.step_ranker(ckpt)
    return None


def run(items, arm, depth, nodes, timeout, top, project, progress=True,
        ckpt=None):
    rank = arm_ranker(arm, ckpt)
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
               # The bench is Mathlib restated: a declaration can be closed by
               # rewriting with the lemma it is named after. That is a real
               # derivation of a renamed copy and a worthless proof of the
               # theorem, so it is counted and kept apart.
               "self_reference": any(item["name"] in step
                                     for step in (res.get("steps") or [])),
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
    self_ref = [r for r in closed if r.get("self_reference")]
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
        "self_reference": len(self_ref),
        "real_closures": len(closed) - len(self_ref),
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
    ap.add_argument("--ckpt", default=None,
                    help="a trained step checkpoint for the model arm")
    ap.add_argument("--limit", type=int, default=0, help="0 means all of them")
    ap.add_argument("--depth", type=int, default=stepsearch.MAX_DEPTH)
    ap.add_argument("--nodes", type=int, default=stepsearch.MAX_NODES)
    ap.add_argument("--top", type=int, default=5,
                    help="retrieved names offered as steps; 0 disables")
    ap.add_argument("--timeout", type=int, default=300)
    ap.add_argument("--project", default=None)
    ap.add_argument("--out", default=DEFAULT_OUT)
    ap.add_argument("--census", action="store_true",
                    help="count the statements that do not elaborate, then stop")
    ap.add_argument("--calibrate", action="store_true",
                    help="census the statements, re-measure the ladder on the "
                         "ones that elaborate, and write ladder.json")
    ap.add_argument("--ladder-file", default=None,
                    help="ladder.json: drop what never elaborated and take the "
                         "cost from it instead of from the artifact")
    a = ap.parse_args()

    project = a.project or leancheck.default_project()
    rows = load_rows(a.items)
    if a.ladder_file:
        rows = apply_ladder(a.ladder_file, rows)
    items = stratum(rows, a.which)
    if a.limit:
        items = items[:a.limit]
    if a.census or a.calibrate:
        whole = load_rows(a.items)
        got = census(whole, project, timeout=a.timeout)
        print("CENSUS n=%d no_elab=%d %.0fs"
              % (got["n"], got["no_elab"], got["seconds"]), flush=True)
        for k, msg in sorted(got["broken"].items()):
            print("  NO-ELAB %-44s %s" % (whole[k]["name"][:44], msg),
                  flush=True)
        if not a.calibrate:
            print("CENSUS-DONE %s" % json.dumps(
                {"n": got["n"], "no_elab": got["no_elab"]}))
            return
        alive = [whole[k] for k in range(len(whole)) if k not in got["broken"]]
        print("LADDER over %d declarations that elaborate" % len(alive),
              flush=True)
        cal = ladder_costs(alive, project, timeout=a.timeout)
        out = {"n": len(whole), "no_elab": len(got["broken"]),
               "elaborating": len(alive),
               "cost": {alive[j]["i"]: pos for j, pos in cal["cost"].items()},
               "order": cal["order"], "seconds": cal["seconds"],
               "no_elab_names": [whole[k]["name"]
                                 for k in sorted(got["broken"])],
               "broken": {whole[k]["name"]: msg
                          for k, msg in sorted(got["broken"].items())}}
        os.makedirs(a.out, exist_ok=True)
        with open(os.path.join(a.out, "ladder.json"), "w",
                  encoding="utf-8") as fh:
            json.dump(out, fh, indent=2)
        hist = {}
        for pos in out["cost"].values():
            hist[str(pos)] = hist.get(str(pos), 0) + 1
        print("LADDER closed=%d/%d histogram=%s"
              % (len(out["cost"]), len(alive),
                 json.dumps(hist, sort_keys=True)), flush=True)
        print("CALIBRATE-DONE")
        return
    os.makedirs(a.out, exist_ok=True)
    print("BENCH which=%s arm=%s n=%d depth=%d nodes=%d top=%d project=%s"
          % (a.which, a.arm, len(items), a.depth, a.nodes, a.top, project),
          flush=True)

    rows, seconds = run(items, a.arm, a.depth, a.nodes, a.timeout, a.top,
                        project, ckpt=a.ckpt)
    summary = summarise(rows, a.arm, a.which, seconds)
    summary["ladder_file"] = a.ladder_file
    summary["ckpt"] = a.ckpt
    summary["depth"], summary["nodes"], summary["top"] = a.depth, a.nodes, a.top
    name = "%s-%s.jsonl" % (a.which, a.arm)
    with open(os.path.join(a.out, name), "w", encoding="utf-8") as fh:
        for row in rows:
            fh.write(json.dumps(row, ensure_ascii=False) + "\n")
    with open(os.path.join(a.out, "%s-%s.summary.json" % (a.which, a.arm)),
              "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2)

    print("SUMMARY closed=%d/%d (open for search %d, no-elab %d) real=%d "
          "self-ref=%d verified=%d newly=%d cheaper=%d same=%d costlier=%d "
          "compiles=%d (%.2f/decl) %.0fs"
          % (summary["closed"], summary["n"], summary["open_for_search"],
             summary["no_elab"], summary["real_closures"],
             summary["self_reference"], summary["verified"],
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
