"""Close the bench instead of ranking it.

``retrieval_bench.py`` measures where the gold lemma lands in the top ten.
Rank is a proxy; the number the loop actually spends is whether a candidate
closes the goal. This runs that measurement on the same 47 verified pairs.

Each item becomes one Lean file with many ``example`` blocks: the verified
gold proof as a control, the ladder rungs (``decide``, ``omega``, ``ring``,
``simp``, ``positivity``, ``rfl``, ``norm_num``, ``linarith``), then each
retrieved name in the pipeline's own template forms (``exact L``, ``exact L
_``, ``exact L _ _``, ``simpa using L _``, ``simp [L]``, ``rw [L]``, imported
from ``hybrid.STAGE2_RUNGS`` so the two inventories cannot drift). One compile
per item:
a failing ``example`` does not abort the file, and Lean's diagnostics carry
line numbers, so every attempt is scored by the line it sits on. The gold
control is what makes that sound - if it does not come back clean the item
is recorded as unknown rather than counted either way.

Two counters matter, and they are different questions:

- ``ladder`` closed it: the rungs alone proved the goal, no premise needed.
- ``retrieved`` closed it: a name the retriever proposed slotted into a
  template. The item is also counted in ``retrieved_marginal`` when the
  ladder did not close it, which is the retrievability the loop is paying
  for.

Usage:
    python bench_close.py                       # both retrievers
    python bench_close.py --backend embed --top 5
    python bench_close.py --embed-vec /tmp/emb_full.npy
"""

import argparse
import json
import os
import re
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "corpus"))
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))
sys.path.insert(0, os.path.join(HERE, os.pardir, "prover"))
from rebar_paths import mathlib_project  # noqa: E402

LINENO_RE = re.compile(r":(\d+):\d+: error(?:\([^)]*\))?: ")

def ladder(goal):
    """The pipeline's own ladder, plus witness enumeration for existentials.

    This used to be a hand-copied tuple of eight forms while ``tactics.LADDER``
    has thirteen - the same drift that once hid ``rw [L]`` from the premise
    forms, and it undercounted the ladder by exactly the rungs it lacked.
    """
    import tactics
    return tuple("by " + script for _name, script in tactics.rungs_for(goal))


def forms():
    """The pipeline's own rung inventory, not a copy of it.

    The first version of this file hard-coded five forms and quietly left out
    ``rw [L]``, which the pipeline has and which closes set identities that
    ``simp`` cannot move (``Set.inter_comm`` is not a simp lemma: Lean answers
    "simp made no progress"). Both retrievers were undercounted by that gap.
    """
    from hybrid import STAGE2_RUNGS
    return tuple(tpl for _label, tpl in STAGE2_RUNGS)


def search_forms(goal):
    """The search stage's inventory: name-free rungs plus enumerated hints.

    Imported from ``hybrid`` for the same reason ``forms`` is: the bench and
    the pipeline have to measure the same thing. These attempts do not need a
    retrieved name - Lean chooses the term - so they also close goals where
    the retriever ranked the gold lemma out of reach.
    """
    from hybrid import search_rungs
    return tuple(script for _label, script in search_rungs(goal))


def parse(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("--backend", choices=["lexical", "embed", "both"],
                    default="both")
    ap.add_argument("--top", type=int, default=5)
    ap.add_argument("--mode", default="cosine")
    ap.add_argument("--project", default=mathlib_project() or None)
    ap.add_argument("--limit", type=int, default=0,
                    help="only the first N items (smoke tests)")
    ap.add_argument("--bench", default="mathbench",
                    choices=["mathbench", "mathhard"],
                    help="which verified bench to close")
    ap.add_argument("--embed-vec", default="")
    ap.add_argument("--embed-names", default="")
    ap.add_argument("--embed-backend", default="static",
                    choices=["static", "transformer"])
    ap.add_argument("--json", default=os.path.join(
        os.path.dirname(HERE), "research", "results", "bench_close.json"))
    return ap.parse_args(argv)


def build(goal, control, plan):
    """One file: control first, then every attempt on its own line.

    No ``set_option autoImplicit false``: the bench statements leave their
    type variables implicit (``(l : List α) : l ++ [] = l``), exactly as the
    gold proofs were verified, and turning the option off would make every
    attempt on those items - the control included - fail on an unknown
    identifier rather than on the mathematics.
    """
    lines = ["import Mathlib"]
    marks = []

    def add(stage, cand):
        start = len(lines) + 1
        lines.extend(("example %s := %s" % (goal, cand)).split("\n"))
        marks.append({"stage": stage, "cand": cand,
                      "start": start, "end": len(lines)})

    add("gold", control)
    for stage, cand in plan:
        add(stage, cand)
    return "\n".join(lines) + "\n", marks


def failed_lines(raw):
    """Line numbers Lean errored on; -1 when an error has no location.

    Lean tags its diagnostics (``error(lean.unknownIdentifier): ...``) as
    often as it leaves them bare (``error: ...``), and only the first form
    carries a line. Missing that distinction silently scores every attempt
    as a success, which is what the first run of this file did.
    """
    bad = set()
    for line in (raw or "").splitlines():
        m = LINENO_RE.search(line)
        if m:
            bad.add(int(m.group(1)))
        elif re.match(r"^error\b", line.strip()):
            bad.add(-1)
    return bad


def close_item(goal, control, names, project, timeout=900):
    """Compile every attempt for one item; say which stage closed it."""
    plan = [("ladder", rung) for rung in ladder(goal)]
    plan += [("retrieved", form % name) for name in names for form in forms()]
    plan += [("search", cand) for cand in search_forms(goal)]
    src, marks = build(goal, control, plan)
    try:
        res = _lean(src, project, timeout)
    except Exception as err:  # noqa: BLE001 - a crash is a dropped item
        return {"ok": None, "why": str(err)[:160], "seconds": 0.0,
                "names": names, "cand": None, "stage": None, "compiles": 0}
    bad = failed_lines(res.get("raw", ""))
    if -1 in bad:
        return {"ok": None, "why": "unattributed error", "names": names,
                "seconds": res.get("seconds", 0.0), "cand": None,
                "stage": None, "compiles": 0}
    # An attempt owns a line span, not a line: a multi-line proof that fails
    # on its second tactic line used to look clean, because only the first
    # line of each attempt was marked. That scored the hard bench's limits
    # as closed by ``decide`` when Lean had rejected them.
    def _failed(m):
        return any(m["start"] <= b <= m["end"] for b in bad)

    good = [m for m in marks if not _failed(m)]
    if not good or good[0]["stage"] != "gold":
        first = (res.get("errors") or ["no diagnostic"])[0]
        return {"ok": None, "why": "control failed: " + first[:120],
                "names": names, "seconds": res.get("seconds", 0.0),
                "cand": None, "stage": None, "compiles": len(good)}
    hit = good[1] if len(good) > 1 else None
    return {"ok": True if hit else False, "why": "", "names": names,
            "seconds": res.get("seconds", 0.0),
            "cand": hit["cand"] if hit else None,
            "stage": hit["stage"] if hit else None,
            "compiles": len(good) - 1}


def _lean(src, project, timeout):
    import leancheck
    return leancheck.compile_lean(src, project=project, timeout=timeout)


def summarise(name, rows):
    n = len(rows)
    known = [r for r in rows if r["ok"] is not None]
    closed = [r for r in known if r["ok"]]
    by_stage = {s: sum(1 for r in closed if r["stage"] == s)
                for s in ("ladder", "retrieved", "search")}
    ladder_closed = {r["id"] for r in closed if r["stage"] == "ladder"}
    marginal = [r for r in closed
                if r["stage"] == "retrieved" and r["id"] not in ladder_closed]
    topics = {}
    for r in rows:
        t = topics.setdefault(r["topic"], {"n": 0, "ladder": 0, "retrieved": 0,
                                           "search": 0, "unknown": 0})
        t["n"] += 1
        if r["ok"] is None:
            t["unknown"] += 1
        elif r["stage"]:
            t[r["stage"]] += 1
    return {"name": name, "n": n, "known": len(known),
            "unknown": n - len(known), "closed": len(closed),
            "ladder": by_stage["ladder"], "retrieved": by_stage["retrieved"],
            "search": by_stage["search"],
            "retrieved_marginal": len(marginal),
            "topics": {k: v for k, v in sorted(topics.items())},
            "seconds": round(sum(r["seconds"] for r in rows), 1),
            "rows": rows}


def main(argv=None):
    args = parse(argv or sys.argv[1:])
    if args.embed_vec:
        os.environ["REBAR_PREMISE_EMB"] = args.embed_vec
    if args.embed_names:
        os.environ["REBAR_PREMISE_EMB_NAMES"] = args.embed_names
    os.environ["REBAR_EMB_BACKEND"] = args.embed_backend

    bench = __import__(args.bench)
    import premise_emb
    from retrieval_bench import DROP

    items = bench.items()
    if not items:
        raise SystemExit("no verified bench: python %s.py --verify"
                         % args.bench)
    if args.limit:
        items = items[:args.limit]
    print("bench_close: %d verified items, top %d names, project %s"
          % (len(items), args.top, args.project), flush=True)

    backends = []
    if args.backend in ("lexical", "both"):
        import premise
        data = premise.load()
        if data is None:
            raise SystemExit("no lexical index: python premise.py --build")
        backends.append(("lexical idf (%s)" % args.mode,
                         lambda q, top, d=data: premise.retrieve(
                             d, q, top=top, mode=args.mode)))
    if args.backend in ("embed", "both"):
        data = premise_emb.load()
        if data is None:
            raise SystemExit("no embedding index: python premise_emb.py --build")
        backends.append(("static encoder",
                         lambda q, top, d=data: premise_emb.retrieve(
                             d, q, top=top)))

    results = []
    for name, retrieve in backends:
        rows = []
        t0 = time.time()
        for item in items:
            goal = premise_emb.goal_text(item["statement"])
            names = [r["name"] for r in retrieve(goal, top=args.top + 8)
                     if not any(r["name"].startswith(p) for p in DROP)]
            names = names[:args.top]
            row = close_item(goal, item["gold"], names, args.project)
            row.update({"id": item["id"], "topic": item["topic"],
                        "lemma": item["lemma"]})
            rows.append(row)
            print("  %-4s %-6s %-9s %s" % (
                item["id"], item["topic"],
                row["stage"] or ("unknown" if row["ok"] is None else "open"),
                (row["cand"] or row["why"])[:52]), flush=True)
        summary = summarise(name, rows)
        summary["bench"] = args.bench
        results.append(summary)
        print("  %-20s closed %d/%d (ladder %d, retrieved %d, marginal %d, "
              "search %d) in %.0fs" % (name, summary["closed"], summary["n"],
                                       summary["ladder"], summary["retrieved"],
                                       summary["retrieved_marginal"],
                                       summary["search"],
                            time.time() - t0), flush=True)

    head = "%-24s %3s %8s %8s %8s %9s %7s" % (
        "retriever", "n", "closed", "ladder", "retrieved", "marginal", "unknown")
    print(head)
    print("-" * len(head))
    for r in results:
        print("%-24s %3d %8s %8d %9d %9d %7d" % (
            r["name"], r["n"], "%d/%d" % (r["closed"], r["n"]),
            r["ladder"], r["retrieved"], r["retrieved_marginal"],
            r["unknown"]))
    for r in results:
        print("  %-20s by topic: %s" % (
            r["name"],
            {k: "%d/%d closed (l%d r%d s%d)"
                % (v["ladder"] + v["retrieved"] + v["search"], v["n"],
                   v["ladder"], v["retrieved"], v["search"])
             for k, v in r["topics"].items()}))

    if len(results) == 2:
        a = {r["id"] for r in results[0]["rows"] if r["ok"]}
        b = {r["id"] for r in results[1]["rows"] if r["ok"]}
        print("  union closed (either retriever): %d/%d"
              % (len(a | b), len(items)))
        print("  encoder-only closes: %s"
              % (", ".join(sorted(b - a)) or "none"))

    os.makedirs(os.path.dirname(args.json), exist_ok=True)
    with open(args.json, "w") as fh:
        json.dump({"n": len(items), "top": args.top, "results": results},
                  fh, indent=1)
    print("wrote %s" % os.path.relpath(args.json))
    return 0


if __name__ == "__main__":
    sys.exit(main())
