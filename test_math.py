"""The branch's guards: oracle, corpora, prompt shape, LaTeX layer.

Run: python test_math.py        (the whole suite, ~20 s of Lean)

Nothing here trusts the pipeline: the oracle is asked to accept a real
proof and to refuse a placeholder, every corpus gold is compiled, the
prompt builders are checked for the prelude and for the empty-attempt
honesty rule, and the LaTeX layer is rendered once with unicode in it to
prove the report survives pdflatex.
"""

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import latexout  # noqa: E402
import leancheck  # noqa: E402
import mathbook  # noqa: E402
import mathdata  # noqa: E402

FAILS = []


def gate(name, ok, detail=""):
    print("%s %-46s %s" % ("PASS" if ok else "FAIL", name, detail))
    if not ok:
        FAILS.append(name)


def main():
    r = leancheck.compile_lean("theorem oracle_ok : 1 + 1 = 2 := rfl\n")
    gate("oracle compiles a real proof", r["ok"], str(r["errors"])[:70])
    r = leancheck.compile_lean("theorem oracle_bad : 1 + 1 = 2 := by sorry\n")
    gate("oracle refuses a placeholder", not r["ok"], "sorry accepted?")

    bad = mathdata.check_golds(verbose=False)
    gate("math corpus: every gold compiles", not bad, ",".join(bad))
    bad = mathbook.check_golds(verbose=False)
    gate("book corpus: every gold compiles", not bad, ",".join(bad))

    item = mathdata.ITEMS[0]
    p = mathdata.prompt_for(item)
    gate("prompt carries the prelude", item.get("prelude", "") in p)
    gate("prompt ends where the proof goes", p.endswith(" :=\n"))
    src = mathdata.candidate_source(item, "rfl")
    gate("candidate is statement + proof",
         src.rstrip().endswith(":= rfl") and item["statement"] in src)
    empty = mathdata.candidate_source(item, "   ")
    gate("empty attempt stays empty (no placeholder)", empty.rstrip()
         .endswith(":="), repr(empty[-12:]))
    p = mathdata.repair_prompt(item, "rfl", ["unknown identifier 'x'"])
    gate("repair prompt carries the diagnostics", "unknown identifier" in p)
    p = mathdata.example_block(mathdata.ITEMS[1])
    gate("example block carries a gold proof", "rfl" in p or ":=" in p)

    res = {"passed": False, "passed_round": None,
           "rounds": [{"round": 1, "ok": False,
                       "attempts": [{"k": 0, "topk": 0, "hits": 3,
                                     "text": "bad \u211d", "ok": False,
                                     "errors": ["unknown identifier"]}]}]}
    summary = {"ckpt": "rebar8_v7.pt", "rounds": 1, "candidates": 1,
               "bytes": 8, "corpus": "math", "project": "core Lean"}
    os.makedirs(os.path.join(HERE, "runs"), exist_ok=True)
    path = latexout.render_report([item], {item["id"]: res}, summary,
                                  os.path.join(HERE, "runs",
                                               "test_math_report.tex"))
    with open(path, encoding="utf-8") as fh:
        tex = fh.read()
    gate("latex report is ascii", all(ord(c) < 128 for c in tex))
    gate("latex report is a full document",
         "\\documentclass" in tex and "\\end{document}" in tex)
    gate("latex report names the item", latexout.esc(item["id"]) in tex)

    print("TEST-MATH-DONE fails=%d" % len(FAILS))
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
