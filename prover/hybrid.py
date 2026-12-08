"""The hybrid: search first, then a retrieved premise inside a rung template.

Two measured facts shape this. The tactic ladder (option C) closes whatever
generic automation reaches - 27/28 on the original corpus. The suffix table
(option B) can only copy a page that already exists, and at 16-byte keys a
real Mathlib book covers 0/28 of those statements. What is left after the
ladder is the lemma-application residue: statements whose proof is the
*name* of a lemma plus its arguments.

That residue is where retrieval belongs. Stage 2 asks ``premise`` for the
top-k declarations whose statements resemble the goal, then substitutes each
name into a rung template - ``exact L _ _``, ``simpa using L _``,
``simp [L]``, ``rw [L]``. The template is codegen's machinery and the lemma
name is its rename: nothing is composed, every candidate is a substitution
the oracle accepts or rejects.

Because retrieval and the rung templates fail for different reasons, an
item the ladder leaves open is run twice: once with the retrieved names and
once with the gold lemma's name, as an upper bound on what the templates
can express. "retrieved closed" against "oracle closed" separates a
retrieval miss from a plumbing miss, and the ledger flags the case that
matters: the oracle closes it, retrieval never offered the name.

Usage:
    python hybrid.py [--items lem_sin,lem_id] [--top 3]
                     [--project /home/eclipse/mathlib4]
                     [--out research/results/hybrid] [--latex] [--timeout 120]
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

import latexout  # noqa: E402
import leancheck  # noqa: E402
import mathdata  # noqa: E402
import mathlemma  # noqa: E402
import premise  # noqa: E402
import tactics  # noqa: E402

# The retrieval half is pluggable so the two scorers are measured by the
# same pipeline: ``premise`` (token overlap) or ``premise_emb`` (encoder
# cosine). main() swaps it, --premises picks it.
PREMISE = premise

# Ordered cheapest first: an exact application costs one elaboration, a
# rewrite costs the rewriter's walk over the goal.
STAGE2_RUNGS = [
    ("exact L", "by exact %s"),
    ("exact L _", "by exact %s _"),
    ("exact L _ _", "by exact %s _ _"),
    # ``exact L`` cannot reach a lemma whose premises live in the context: its
    # holes are not inferable ("don't know how to synthesize placeholder for
    # hab"), and naming them is item-specific. ``refine`` with the premises as
    # holes and ``assumption`` to fill them is generic, and leaving the last
    # argument a hole lets the goal fix it - ``refine L ?_ ?_ _ <;> assumption``
    # closes what no ``exact`` arity could.
    ("refine L ?_ asm", "by refine %s ?_ <;> assumption"),
    ("refine L ?_ ?_ asm", "by refine %s ?_ ?_ <;> assumption"),
    ("refine L ?_ ?_ _ asm", "by refine %s ?_ ?_ _ <;> assumption"),
    ("simpa using L _", "by simpa using %s _"),
    ("simp [L]", "by simp [%s]"),
    ("rw [L]", "by rw [%s]"),
]

# Name-free rungs. Every rung above is a template for a name the retriever
# chose; these choose the name themselves, by unifying candidate conclusions
# against the goal. Ordered cheapest first: two seconds for a congruence or a
# bound, eight to twelve for a library search, which is why they come last.
SEARCH_RUNGS = [
    ("gcongr", "by gcongr"),
    ("bound", "by bound"),
    ("apply?", "by apply?"),
    ("exact?", "by exact?"),
]

REAL_VAR_RE = re.compile(r"\((\w+)\s*:\s*\u211d\)")


def hint_terms(goal, span=1):
    """Candidate ``nlinarith`` hints built from the goal's real variables.

    ``0 \u2264 x ^ 2 + 2 * x + 1`` is one tactic away, but ``nlinarith`` cannot
    guess the square that closes it: ``nlinarith [sq_nonneg (x + 1)]`` does, in
    two seconds, and ``nlinarith`` alone does not. The grammar is deliberately
    small - a variable or a variable shifted by a small integer, squared -
    because every candidate is a compile.
    """
    out = []
    for var in REAL_VAR_RE.findall(goal):
        out.append("sq_nonneg %s" % var)
        for k in range(1, span + 1):
            out.append("sq_nonneg (%s + %d)" % (var, k))
            out.append("sq_nonneg (%s - %d)" % (var, k))
    return out


def search_rungs(goal):
    """The search inventory for one goal: name-free tactics, then hints."""
    out = list(SEARCH_RUNGS)
    for hint in hint_terms(goal):
        out.append(("nlinarith [%s]" % hint, "by nlinarith [%s]" % hint))
    return out


def stage2(item, names, project, timeout):
    """Substitute each name into each rung; first close wins."""
    log = []
    t0 = time.time()
    for name in names:
        for label, tpl in STAGE2_RUNGS:
            src = mathdata.candidate_source(item, tpl % name)
            res = leancheck.compile_lean(src, project=project, timeout=timeout)
            log.append({"premise": name, "rung": label, "ok": res["ok"],
                        "errors": res["errors"][:2],
                        "seconds": round(res["seconds"], 2)})
            if res["ok"]:
                return {"solved": True, "premise": name, "rung": label,
                        "tried": len(log), "log": log,
                        "seconds": round(time.time() - t0, 1),
                        "proof": tpl % name}
    return {"solved": False, "premise": None, "rung": None,
            "tried": len(log), "log": log,
            "seconds": round(time.time() - t0, 1), "proof": None}


def stage3(item, project, timeout):
    """The search stage: no retrieved name, Lean picks the term.

    Everything above this assumed the retriever had chosen the lemma, then
    asked a text template to fit it. These four rungs do the choosing with
    unification over the environment, which is the one thing an embedding
    cannot do - measured, one goal at a time, on the eight hard bench goals
    the cheap stages leave open: ``apply?`` proves the chain rule and the
    polynomial derivative in eight seconds and a seven-ply induction sum in
    twelve, ``gcongr`` and ``bound`` prove an inequality in two. The hint
    rungs are the same idea one level down: ``nlinarith`` cannot guess the
    square it needs, so the goal's own variables are squared and enumerated.
    """
    log = []
    t0 = time.time()
    for label, script in search_rungs(item["statement"]):
        src = mathdata.candidate_source(item, script)
        res = leancheck.compile_lean(src, project=project, timeout=timeout)
        log.append({"rung": label, "ok": res["ok"],
                    "errors": res["errors"][:2],
                    "seconds": round(res["seconds"], 2)})
        if res["ok"]:
            return {"solved": True, "rung": label, "tried": len(log),
                    "log": log, "seconds": round(time.time() - t0, 1),
                    "proof": script}
    return {"solved": False, "rung": None, "tried": len(log), "log": log,
            "seconds": round(time.time() - t0, 1), "proof": None}


def run_item(item, data, args):
    st1 = tactics.solve(item, args.project, args.timeout)
    row = {"id": item["id"], "title": item["title"], "stage1": st1,
           "solved": st1["solved"], "stage": "ladder" if st1["solved"] else None,
           "retrieved": None, "recall": None, "cells": {},
           "stage2": None, "stage3": None, "flag": None}
    if st1["solved"]:
        return row

    names = [r["name"] for r in PREMISE.retrieve(data, item["statement"],
                                                 top=args.top)]
    row["retrieved"] = names
    row["recall"] = item.get("lemma") in names

    cells = [("retrieved", names)]
    gold = item.get("lemma")
    if gold and gold not in names:
        cells.append(("oracle", [gold]))

    for label, cell_names in cells:
        res = stage2(item, cell_names, args.project, args.timeout)
        row["cells"][label] = {k: res[k] for k in
                               ("solved", "premise", "rung", "tried",
                                "seconds", "proof")}
        if res["solved"]:
            row.update({"solved": True, "stage": "premise" if label == "retrieved"
                        else "premise_oracle", "stage2": res})
            if label == "oracle":
                row["flag"] = "retrieval missed the gold lemma"
            return row
    # Nothing a retrieved name could do closed it; let Lean choose the name.
    res = stage3(item, args.project, args.timeout)
    row["stage3"] = res
    if res["solved"]:
        row.update({"solved": True, "stage": "search"})
        return row
    row["stage2"] = None
    row["flag"] = ("templates could not express the gold application"
                   if gold else None)
    return row


def summarize(rows, args):
    by = {"ladder": [], "premise": [], "premise_oracle": [], "search": [],
          "open": []}
    for r in rows.values():
        by[r["stage"] if r["solved"] else "open"].append(r["id"])
    compiles = sum(r["stage1"]["tried"] for r in rows.values())
    compiles += sum(c["tried"] for r in rows.values()
                    for c in r["cells"].values())
    compiles += sum(r["stage3"]["tried"] for r in rows.values()
                    if r["stage3"])
    recalls = [r for r in rows.values() if r["recall"] is not None]
    return {
        "items": len(rows),
        "solved": len(rows) - len(by["open"]),
        "ladder_closed": len(by["ladder"]),
        "retrieved_closed": len(by["premise"]),
        "oracle_closed": len(by["premise_oracle"]),
        "search_closed": len(by["search"]),
        "open": by["open"],
        "top_k": args.top,
        "compiles": compiles,
        "seconds": round(sum(r["stage1"]["seconds"] for r in rows.values())
                         + sum(c["seconds"] for r in rows.values()
                               for c in r["cells"].values())
                         + sum(r["stage3"]["seconds"] for r in rows.values()
                               if r["stage3"]), 1),
        "recall_hits": sum(1 for r in recalls if r["recall"]),
        "recall_n": len(recalls),
        "premises": args.premises,
        "retrieval_missed_but_oracle_closed": [
            r["id"] for r in rows.values()
            if r["flag"] == "retrieval missed the gold lemma"],
        "mode": "ladder, then a retrieved premise in a rung template, then a"
                " library search",
        "project": args.project,
    }


def render(items, rows, summary, path):
    prelude = tactics.TEX_PRELUDE.replace(
        "a symbolic tactic ladder as the repair baseline",
        "search first, then a retrieved premise in a rung template")
    out = [prelude,
           "\\noindent Model: none. Oracle: %s. Stage 1 is a fixed ladder of "
           "generic tactics. Stage 2 retrieves the top %d Mathlib declarations "
           "by lexical similarity of statements and substitutes each name into "
           "a rung template; where that fails, the gold lemma's name is tried "
           "as an upper bound on what the templates can express. Corpus: %d "
           "statements whose proof is a single lemma application, every gold "
           "verified before the run."
           % (latexout.esc(summary["project"]), summary["top_k"],
              len(items))]
    table = []
    for item in items:
        r = rows[item["id"]]
        if r["stage"] == "ladder":
            by = "ladder: %s" % latexout.esc(r["stage1"]["rung"])
        elif r["stage"] == "premise":
            by = "retrieved: %s" % latexout.esc(
                (r["stage2"]["proof"] or "").replace("by ", ""))
        elif r["stage"] == "premise_oracle":
            by = "gold name: %s" % latexout.esc(
                (r["stage2"]["proof"] or "").replace("by ", ""))
        else:
            by = "--"
        tried = r["stage1"]["tried"] + sum(c["tried"]
                                           for c in r["cells"].values())
        table.append("%s & %s & \\texttt{%s} & %d \\\\" % (
            latexout.esc(item["id"]),
            "\\ok" if r["solved"] else "\\nok", by, tried))
    out.append("\\section*{Summary}\n\\begin{tabular}{llrr}\n\\hline\n"
               "item & verdict & closed by & oracle calls \\\\\n\\hline\n"
               + "\n".join(table) + "\n\\hline\n\\end{tabular}\n")
    out.append("\\noindent Ladder closed %d of %d. The ladder plus retrieved "
               "premises closed %d; with the gold lemma's name handed over, "
               "the templates close %d. %d oracle calls, %.0f s. Retrieval put "
               "the gold lemma in the top %d for %d of the %d items that "
               "reached stage 2; it missed the name on %s."
               % (summary["ladder_closed"], summary["items"],
                  summary["ladder_closed"] + summary["retrieved_closed"],
                  summary["ladder_closed"] + summary["retrieved_closed"]
                  + summary["oracle_closed"], summary["compiles"],
                  summary["seconds"], summary["top_k"], summary["recall_hits"],
                  summary["recall_n"],
                  ", ".join(latexout.esc(i)
                            for i in summary["retrieval_missed_but_oracle_closed"])
                  or "nothing stage 2 could have used"))
    for item in items:
        r = rows[item["id"]]
        out.append("\\section*{%s}" % latexout.esc(item["id"]))
        out.append(latexout.listing(
            "%s%s := %s" % (item.get("prelude", ""), item["statement"],
                            item["gold"]), "gold proof"))
        if r["stage2"] and r["stage2"]["proof"]:
            out.append(latexout.listing(r["stage2"]["proof"],
                                        "retrieved substitution"))
        if r.get("retrieved"):
            out.append("\\noindent Retrieved: %s."
                       % ", ".join("\\texttt{%s}" % latexout.esc(n)
                                   for n in r["retrieved"]))
        for label, cell in (r["cells"] or {}).items():
            if not cell["tried"]:
                continue
            out.append("\\noindent %s cell: %s."
                       % (latexout.esc(label),
                          "closed" if cell["solved"] else "open"))
    out.append("\n\\end{document}\n")
    with open(path, "w", encoding="utf-8") as fh:
        fh.write("".join(out))
    return path


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--items", default="")
    ap.add_argument("--top", type=int, default=3)
    ap.add_argument("--project", default="/home/eclipse/mathlib4")
    ap.add_argument("--out", default=os.path.join(os.path.dirname(HERE), "research", "results", "hybrid"))
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--premises", choices=["lexical", "embed"],
                    default="lexical")
    ap.add_argument("--latex", action="store_true")
    args = ap.parse_args()

    global PREMISE
    if args.premises == "embed":
        import premise_emb
        PREMISE = premise_emb

    items = mathlemma.items(latex=True)
    if args.items:
        want = set(args.items.split(","))
        items = [i for i in items if i["id"] in want]
    data = PREMISE.load()
    if data is None:
        print("no premise index (%s); build it first" % args.premises,
              file=sys.stderr)
        return 2

    os.makedirs(args.out, exist_ok=True)
    rows = {}
    for item in items:
        row = run_item(item, data, args)
        rows[item["id"]] = row
        print("%-12s %-6s %-15s %s"
              % (item["id"], "CLOSE" if row["solved"] else "open",
                 row["stage"] or "-",
                 (row["stage2"] or {}).get("proof") or ""), flush=True)

    summary = summarize(rows, args)
    with open(os.path.join(args.out, "summary.json"), "w",
              encoding="utf-8") as fh:
        json.dump({"summary": summary, "rows": rows}, fh, indent=1)
    if args.latex:
        render(items, rows, summary, os.path.join(args.out, "report.tex"))
        print("LATEX %s" % os.path.join(args.out, "report.tex"), flush=True)
    print("HYBRID-DONE %s" % json.dumps(summary), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
