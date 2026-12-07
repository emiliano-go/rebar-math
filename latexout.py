"""LaTeX output layer: this branch reports in LaTeX, never markdown.

Every measurement the math branch produces (corpus statements, gold
proofs, model attempts, Lean diagnostics, per-round verdicts) is
rendered into a standalone LaTeX document. ``render_report`` writes
``report.tex``; ``pdflatex`` turns it into the PDF the branch delivers.

The escaping is deliberately small: the corpus is ASCII theorem text and
ASCII Lean, so the six specials plus the backslash cover it.
"""

import os


PRELUDE = r"""\documentclass[11pt]{article}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb}
\usepackage{listings}
\usepackage{xcolor}
\definecolor{ok}{RGB}{0,110,40}
\definecolor{bad}{RGB}{150,20,20}
\lstset{basicstyle=\ttfamily\footnotesize,breaklines=true,frame=single,
        columns=fullflexible,keepspaces=true}
\newenvironment{statement}{\begin{quote}\itshape}{\end{quote}}
\newcommand{\ok}{\textcolor{ok}{\textbf{passed}}}
\newcommand{\nok}{\textcolor{bad}{\textbf{failed}}}
\title{REBAR-math: recursive proof repair with a Lean oracle}
\author{the rebar-math branch}
\begin{document}
\maketitle
"""

POSTLUDE = "\n\\end{document}\n"


def esc(s):
    s = s.replace("\\", r"\textbackslash{}")
    for ch in "&%$#_{}":
        s = s.replace(ch, "\\" + ch)
    s = s.replace("~", r"\textasciitilde{}")
    s = s.replace("^", r"\textasciicircum{}")
    return s


FALLBACK = {"\u211d": "R", "\u211a": "Q", "\U0001d4a1": "nhds", "\u2211": "sum",
            "\u2260": "!=", "\u2208": "in", "\u2264": "<=", "\u2265": ">=",
            "\u2192": "->", "\u2200": "forall", "\u2203": "exists",
            "\u2227": "and", "\u2228": "or", "\u00ac": "not", "\u27e8": "<",
            "\u27e9": ">", "\u03bb": "lambda", "\u03c0": "pi", "\u03b1": "alpha",
            "\u03b2": "beta", "\u00b7": ".", "\u00d7": "x", "\u1dda": "",
            "\u1da0": "", "\u1d62": "i", "\u2202": "d", "\u2264": "<="}


def ascii_safe(text):
    """Listings are verbatim, so unicode cannot survive pdflatex there.

    The corpus is mostly ASCII; Lean's real statements and diagnostics
    carry the mathematical unicode, which is transliterated for the
    listing only. The LaTeX statement itself is authored as LaTeX.
    """
    out = []
    for ch in text:
        out.append(ch if ord(ch) < 128 else FALLBACK.get(ch, "?"))
    return "".join(out)


def listing(code, title=None):
    head = "" if title is None else "\\paragraph*{%s}\n" % esc(title)
    return "%s{\\small\\begin{lstlisting}\n%s\n\\end{lstlisting}}\n" % (
        head, ascii_safe(code))


def item_section(item, result):
    out = ["\\section*{%s}" % esc(item["id"]),
           "\\begin{statement}%s\\end{statement}" % item["latex"],
           listing("%s%s := %s" % (item.get("prelude", ""),
                                   item["statement"], item["gold"]),
                   "gold proof")]
    verdict = "\\ok{} in round %d" % result["passed_round"] \
        if result["passed"] else "\\nok{} in %d rounds" % len(result["rounds"])
    out.append("Verdict: %s.\n" % verdict)
    for rnd in result["rounds"]:
        out.append("\\paragraph*{round %d}" % rnd["round"])
        for a in rnd["attempts"][:2]:
            out.append(listing(a["text"] or " ", "model attempt %d"
                               % (a["k"] + 1)))
            if a["errors"]:
                out.append(listing("\n".join(a["errors"]),
                                   "Lean diagnostics"))
    return "".join(out)


def summary_table(items, results):
    rows = []
    for item in items:
        r = results[item["id"]]
        used = sum(len(rnd["attempts"]) for rnd in r["rounds"])
        pr = str(r["passed_round"]) if r["passed_round"] else "--"
        rows.append("%s & %s & %d & %d \\\\" % (
            esc(item["id"]),
            "\\ok" if r["passed"] else "\\nok",
            used, int(pr) if pr != "--" else 0))
    return ("\\section*{Summary}\n"
            "\\begin{tabular}{llrr}\n"
            "\\hline\nitem & verdict & attempts & round \\\\\n\\hline\n"
            + "\n".join(rows) +
            "\n\\hline\n\\end{tabular}\n")


def render_report(items, results, summary, path):
    """Write the full LaTeX report for one repair run."""
    lines = [PRELUDE]
    lines.append(
        "\\noindent Model: \\texttt{%s}. Oracle: %s. "
        "Loop: %d round(s), %d candidate(s) per round, %d bytes per "
        "candidate. Corpus: %s, %d statements, every gold proof verified by "
        "oracle before the run.\n"
        % (esc(summary["ckpt"]),
           esc(summary.get("project", "core Lean")), summary["rounds"],
           summary["candidates"], summary["bytes"],
           esc(summary.get("corpus", "math")), len(items)))
    lines.append(summary_table(items, results))
    for item in items:
        lines.append(item_section(item, results[item["id"]]))
    lines.append(POSTLUDE)
    with open(path, "w", encoding="utf-8") as fh:
        fh.write("".join(lines))
    return path


if __name__ == "__main__":
    print(esc(r"For $n \in \mathbb{N}$: n_1 & 50% of ~ #2 \\ done"))
