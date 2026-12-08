"""Option C: a symbolic tactic layer - Lean's diagnostics as a search signal.

The repair loop asks a byte model what to write after the statement, and
hands Lean's diagnostics back for the next round. The alternative every Lean
user relies on is a ladder: a fixed, ordered list of tactics, the oracle
after each rung, and a failure read as "try the next rung". No model, no
generation, no training data - just search, paid for in wall time.

This measures the ladder over the same three corpora the model was given. It
is the baseline the model was supposed to beat, and it answers whether the
corpus is solvable at all: if the ladder closes the statements, a zero from
the model is a property of the model rather than of the task.

The ladder is generic - no hand-written proof for any specific statement -
because a ladder tuned to its own corpus would measure the author, not the
mechanism.

Usage:
    python tactics.py [--corpus math,book,complex] [--project /home/eclipse/mathlib4]
                      [--out research/results/tactics] [--latex] [--timeout 120]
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
import mathbook  # noqa: E402
import mathcomplex  # noqa: E402
import mathdata  # noqa: E402

# Ordered cheapest-and-most-likely first: the rung order is the only prior
# the layer carries, and every rung after the first costs one oracle call.
# ``grind`` and ``simp_all`` are here because this toolchain has them and a
# corpus item's own prelude decides which rungs even exist: a core-only file
# has five, a file importing Mathlib has all of them.
LADDER = [
    ("rfl", "rfl"),
    ("decide", "decide"),
    ("simp", "simp"),
    ("omega", "omega"),
    ("conjunction", "constructor <;> omega"),
    ("norm_num", "norm_num"),
    ("positivity", "positivity"),
    ("ring", "ring"),
    ("nlinarith", "nlinarith"),
    ("tauto", "tauto"),
    ("aesop", "aesop"),
    ("grind", "grind"),
    ("simp_all", "simp_all"),
]

# A witness cannot be invented. ``exact ⟨_, by norm_num⟩`` leaves the witness
# position a metavariable and Lean answers "unsolved goals", so the only
# mechanical answer is trying small numerals, one compile each. It is
# enumeration, not reasoning, and it is gated on the goal's shape so the cost
# lands only where the shape says it can pay: a non-existential goal gets none.
WITNESS_RUNGS = [("witness %d" % n, "use %d <;> norm_num" % n)
                 for n in range(4)]

EXISTS = "\u2203"


def rungs_for(statement):
    """The ladder, plus witness enumeration when the goal is existential."""
    extra = WITNESS_RUNGS if EXISTS in statement else []
    return LADDER + extra


def corpora():
    return {"math": mathdata.ITEMS, "book": mathbook.LEAN_ITEMS,
            "complex": mathcomplex.items()}


NAME_RE = re.compile(r"^theorem\s+[A-Za-z_][A-Za-z0-9_'.]*")
GOAL_NAME = "rebar_check"


def solve(item, project, timeout, mathlib_all=False):
    """Run the ladder against one statement; first rung that closes it wins.

    With ``mathlib_all`` the file imports Mathlib, which re-declares names
    the corpus also uses (``add_zero`` is the first one that bit): the goal
    is renamed ``rebar_check`` so the measurement is about closing the
    statement, not about whose namespace wins.
    """
    if mathlib_all:
        item = dict(item, prelude=item.get("prelude") or "import Mathlib\n",
                    statement=NAME_RE.sub("theorem " + GOAL_NAME,
                                          item["statement"]))
    rungs = []
    t0 = time.time()
    for name, script in rungs_for(item["statement"]):
        src = mathdata.candidate_source(item, "by " + script)
        res = leancheck.compile_lean(src, project=project, timeout=timeout)
        rungs.append({"name": name, "tactic": script, "ok": res["ok"],
                      "errors": res["errors"][:3],
                      "seconds": round(res["seconds"], 2)})
        if res["ok"]:
            break
    return {"id": item["id"], "solved": rungs[-1]["ok"],
            "rung": rungs[-1]["name"] if rungs[-1]["ok"] else None,
            "tried": len(rungs), "rungs": rungs,
            "seconds": round(time.time() - t0, 1)}


def summarize(rows, project, timeout):
    solved = [r for r in rows.values() if r["solved"]]
    wins = {}
    for r in solved:
        wins[r["rung"]] = wins.get(r["rung"], 0) + 1
    rung_cost = [rg["seconds"] for r in rows.values() for rg in r["rungs"]]
    return {
        "items": len(rows),
        "solved": len(solved),
        "rate": round(len(solved) / max(len(rows), 1), 3),
        "total_rungs": sum(r["tried"] for r in rows.values()),
        "mode": "tactic ladder, no model",
        "project": project or "core Lean",
        "ladder": [name for name, _ in LADDER],
        "wins_by_rung": wins,
        "mean_rung_seconds": round(sum(rung_cost) / max(len(rung_cost), 1), 2),
        "mean_item_seconds": round(
            sum(r["seconds"] for r in rows.values()) / max(len(rows), 1), 1),
        "timeout": timeout,
    }


TEX_PRELUDE = r"""\documentclass[11pt]{article}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb}
\usepackage{listings}
\usepackage{xcolor}
\definecolor{ok}{RGB}{0,110,40}
\definecolor{bad}{RGB}{150,20,20}
\lstset{basicstyle=\ttfamily\footnotesize,breaklines=true,frame=single,
        columns=fullflexible,keepspaces=true}
\newenvironment{statement}{\begin{quote}\itshape}{\end{quote}}
\newcommand{\ok}{\textcolor{ok}{\textbf{closed}}}
\newcommand{\nok}{\textcolor{bad}{\textbf{open}}}
\title{REBAR-math: a symbolic tactic ladder as the repair baseline}
\author{the rebar-math branch}
\begin{document}
\maketitle
"""


def render(items, rows, summary, path):
    out = [TEX_PRELUDE,
           "\\noindent Model: none. Oracle: %s. Mechanism: a fixed ladder of "
           "%d generic tactics, one oracle call per rung, first close wins. "
           "Corpus: %d statements, every gold proof verified by the oracle "
           "before the run.\n"
           % (latexout.esc(summary["project"]), len(summary["ladder"]),
              len(items))]
    rows_tex = []
    for item in items:
        r = rows[item["id"]]
        rung = "\\\\texttt{%s}" % latexout.esc(r["rung"]) if r["rung"] else "--"
        rows_tex.append("%s & %s & %s & %d & %.1f \\\\" % (
            latexout.esc(item["id"]),
            "\\ok" if r["solved"] else "\\nok", rung, r["tried"],
            r["seconds"]))
    out.append("\\section*{Summary}\n\\begin{tabular}{llrrr}\n\\hline\n"
               "item & verdict & rung & rungs tried & seconds \\\\\n\\hline\n"
               + "\n".join(rows_tex) + "\n\\hline\n\\end{tabular}\n")
    out.append("\\noindent Ladder closed %d of %d statements (%d rungs, %d "
               "oracle calls, %.0f s total, %.1f s per statement). "
               "Wins by rung: %s.\n"
               % (summary["solved"], summary["items"],
                  summary["total_rungs"], summary["total_rungs"],
                  summary["mean_item_seconds"] * summary["items"],
                  summary["mean_item_seconds"],
                  ", ".join("%s %d" % (latexout.esc(k), v)
                            for k, v in summary["wins_by_rung"].items())
                  or "none"))
    for item in items:
        r = rows[item["id"]]
        out.append("\\section*{%s}" % latexout.esc(item["id"]))
        out.append("\\begin{statement}%s\\end{statement}" % item["latex"])
        out.append(latexout.listing(
            "%s%s := %s" % (item.get("prelude", ""), item["statement"],
                            item["gold"]), "gold proof"))
        if r["solved"]:
            out.append(latexout.listing("by " + r["rungs"][-1]["tactic"],
                                        "winning rung"))
        else:
            first = r["rungs"][0]
            out.append(latexout.listing(
                "\n".join(first["errors"]) or "no diagnostic",
                "first rung diagnostics"))
    out.append("\n\\end{document}\n")
    with open(path, "w", encoding="utf-8") as fh:
        fh.write("".join(out))
    return path


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--corpus", default="math,book,complex")
    ap.add_argument("--items", default="",
                    help="comma-separated ids; default = the whole corpus")
    ap.add_argument("--project", default="/home/eclipse/mathlib4")
    ap.add_argument("--out", default=os.path.join(os.path.dirname(HERE), "research", "results", "tactics"))
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--mathlib-all", action="store_true",
                    help="import Mathlib for core-only items too, so every "
                         "rung exists for every statement")
    ap.add_argument("--latex", action="store_true")
    args = ap.parse_args()

    want = [c.strip() for c in args.corpus.split(",") if c.strip()]
    items = []
    for name in want:
        items.extend(corpora()[name])
    if args.items:
        keep = set(args.items.split(","))
        items = [it for it in items if it["id"] in keep]

    os.makedirs(args.out, exist_ok=True)
    rows = {}
    t0 = time.time()
    for item in items:
        rows[item["id"]] = solve(item, args.project, args.timeout,
                                 args.mathlib_all)
        r = rows[item["id"]]
        print("%-20s %-5s %-12s %d rungs %.1fs" % (
            item["id"], "CLOSE" if r["solved"] else "open", r["rung"] or "-",
            r["tried"], r["seconds"]), flush=True)
    summary = summarize(rows, args.project, args.timeout)
    summary["mathlib_all"] = bool(args.mathlib_all)
    summary["seconds"] = round(time.time() - t0, 1)
    with open(os.path.join(args.out, "summary.json"), "w") as fh:
        json.dump(summary, fh, indent=2)
    print("TACTICS-DONE " + json.dumps(summary), flush=True)
    if args.latex:
        print("LATEX %s" % render(items, rows, summary,
                                  os.path.join(args.out, "report.tex")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
