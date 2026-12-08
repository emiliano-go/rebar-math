"""The branch's guards: oracle, corpora, prompt shape, LaTeX layer.

Run: python3 gates_test.py      (the whole suite, ~20 s of Lean)

Nothing here trusts the pipeline: the oracle is asked to accept a real
proof and to refuse a placeholder, every corpus gold is compiled, the
prompt builders are checked for the prelude and for the empty-attempt
honesty rule, and the LaTeX layer is rendered once with unicode in it to
prove the report survives pdflatex.
"""

import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "corpus"))
sys.path.insert(0, os.path.join(HERE, "model"))
sys.path.insert(0, os.path.join(HERE, "prover"))
sys.path.insert(0, os.path.join(HERE, "research"))

import latexout  # noqa: E402
import leancheck  # noqa: E402
from rebar_paths import ckpt  # noqa: E402
import mathbook  # noqa: E402
import mathcomplex  # noqa: E402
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

    # option B prompt: a tight prompt must end exactly on the proof boundary
    tight = mathdata.prompt_for(item, tight=True)
    gate("tight prompt ends at ':=' with no newline",
         tight.endswith(" :=") and not tight.endswith("\n"), repr(tight[-6:]))
    tight = mathdata.repair_prompt(item, "rfl", ["boom"], tight=True)
    gate("tight repair prompt keeps the boundary",
         tight.endswith(" :="), repr(tight[-6:]))

    # option C: the ladder is a ladder, and it closes a trivial statement
    import tactics
    gate("tactics ladder starts at rfl and is non-trivial",
         tactics.LADDER[0][0] == "rfl" and len(tactics.LADDER) >= 5,
         "%d rungs" % len(tactics.LADDER))
    got = tactics.solve(item, None, timeout=60)
    gate("tactics closes 1+0=1 at the first rung",
         got["solved"] and got["rung"] == "rfl", str(got["rung"]))

    # option B: a book must serve a page it certainly holds. The keys are the
    # point: 8-gram keys collide across pages (measured 10/28 clean walks),
    # 16-gram keys are the specificity the core documents (25/28).
    import openbook as ob
    model, _ck = ob.load_model(ckpt(), dev="cpu")
    model.key_order = 16
    bidx, info = ob.build_index(model, ob.gold_blob())
    page = "%s%s := %s" % (item.get("prelude", ""), item["statement"],
                           item["gold"])
    text = page[:-len(item["gold"]) - 1]
    walked = True
    for ch in page[-len(item["gold"]) - 1:]:
        pr = ob.probe(model, bidx, text)
        if not pr["hit"] or pr["byte"] != ord(ch):
            walked = False
            break
        text += ch
    gate("openbook serves a page it holds", walked, repr(page[-10:]))
    gate("openbook index is populated", info["stored"] > 1000, str(info))

    res = {"passed": False, "passed_round": None,
           "rounds": [{"round": 1, "ok": False,
                       "attempts": [{"k": 0, "topk": 0, "hits": 3,
                                     "text": "bad \u211d", "ok": False,
                                     "errors": ["unknown identifier"]}]}]}
    summary = {"ckpt": "rebar8_v7.pt", "rounds": 1, "candidates": 1,
               "bytes": 8, "corpus": "math", "project": "core Lean"}
    out_dir = tempfile.mkdtemp(prefix="math_gate_")
    path = latexout.render_report([item], {item["id"]: res}, summary,
                                  os.path.join(out_dir, "report.tex"))
    with open(path, encoding="utf-8") as fh:
        tex = fh.read()
    gate("latex report keeps its Lean symbols instead of transliterating",
         "\u2203" in tex and "\u211d" in tex,
         repr([c for c in tex if ord(c) > 127][:4]))
    gate("every symbol in the report is typeset by the literate table",
         not [c for c in tex if ord(c) > 127 and c not in latexout.LITERATE],
         repr("".join(sorted({c for c in tex
                              if ord(c) > 127
                              and c not in latexout.LITERATE}))))
    gate("latex report is a full document",
         "\\documentclass" in tex and "\\end{document}" in tex)
    gate("latex report names the item", latexout.esc(item["id"]) in tex)

    # the retrieval layer: tokens must see shape, not just identifiers, and
    # the eval set must be scored rather than asserted
    import premise
    gate("premise tokens carry operators and keep binders",
         "^" in premise.tokens("0 <= x ^ 2")
         and "x" in premise.tokens("0 <= x ^ 2"),
         str(sorted(premise.tokens("0 <= x ^ 2"))))
    gate("premise drops numerals",
         not any(t.isdigit() for t in premise.tokens("0 <= x ^ 2 + 7")),
         str(sorted(premise.tokens("0 <= x ^ 2 + 7"))))
    gate("premise normalises unicode types",
         "Real" in premise.tokens("ℝ")
         and "sqrt" in premise.tokens("√(x ^ 2)"))
    gate("premise eval set is populated",
         len(premise.EVAL) >= 8, str(len(premise.EVAL)))

    # the embedding scorer: the same interface over dense vectors. These are
    # mechanical gates - the recall number is a measurement, not a property,
    # and the real index is built by premise_emb.py --build. Paths and a
    # capped declaration count are set before import so the module constants
    # pick them up and the suite never touches the 176k-declaration index.
    os.environ["REBAR_EMB_MAX"] = "256"
    os.environ["REBAR_PREMISE_EMB"] = "/tmp/test_emb.npy"
    os.environ["REBAR_PREMISE_EMB_NAMES"] = "/tmp/test_emb_names.json"
    os.environ["REBAR_PREMISE_EMB_PROGRESS"] = "/tmp/test_emb.progress.json"
    for junk in ("/tmp/test_emb.npy", "/tmp/test_emb_names.json",
                 "/tmp/test_emb.progress.json"):
        if os.path.exists(junk):
            os.unlink(junk)
    import premise_emb
    built = premise_emb.build()
    gate("embedding index has the encoder's width",
         built["dim"] == 384, str(built["dim"]))
    gate("embedding index covers the capped declarations",
         len(built["names"]) == 256, str(len(built["names"])))
    data_e = premise_emb.load()
    twice = [premise_emb.retrieve(data_e, "Nat.Prime 2", top=3)
             for _ in range(2)]
    gate("embedding retrieve is deterministic and non-empty",
         twice[0] == twice[1] and len(twice[0]) == 3, str(twice[0][:2]))
    again = premise_emb.build()
    gate("embedding build resumes instead of redoing",
         again["resumed_from"] == 256, str(again["resumed_from"]))

    # the template half of the hybrid: a name substituted into a rung
    import hybrid
    import mathlemma
    lem = [i for i in mathlemma.items() if i["id"] == "lem_id"][0]
    sub = hybrid.stage2(lem, ["hasDerivAt_id"],
                        leancheck.default_project(), 120)
    gate("hybrid template closes with the gold name", sub["solved"],
         "%s / %s" % (sub["rung"], sub["tried"]))

    # the bench denominator: every pair carries a gold lemma and a proof
    # that was compiled, and a retriever must not offer tactic-internal
    # declarations as premises.
    import mathbench
    import retrieval_bench
    bench = mathbench.all_items()
    gate("bench has 47 pairs with gold lemma and proof",
         len(bench) == 47
         and all(i.get("lemma") and i.get("gold") for i in bench),
         str(len(bench)))
    gate("bench verification covers every pair",
         len(mathbench.items()) == len(bench), str(len(mathbench.items())))
    import mathhard
    hard = mathhard.items()
    gate("hard bench is verified and complete",
         len(hard) == 14 and all(i.get("gold") for i in hard),
         str(len(hard)))
    probe_goal = "(x : \u211d) : 0 \u2264 x ^ 2 + 2 * x + 1"
    search = [label for label, _script in hybrid.search_rungs(probe_goal)]
    gate("the search stage offers the rungs that need no retrieved name",
         all(l in search for l in ("gcongr", "bound", "apply?", "exact?")),
         str(search))
    gate("the search stage enumerates the hint that closes that inequality",
         "nlinarith [sq_nonneg (x + 1)]" in search, str(search))
    seen = set()
    for it in mathdata.ITEMS + mathbook.LEAN_ITEMS + mathcomplex.items() + hard:
        seen |= set("%s%s%s" % (it.get("prelude", ""), it["statement"],
                                it.get("gold") or ""))
    unset = sorted(c for c in seen
                   if ord(c) > 127 and c not in latexout.LITERATE)
    gate("every corpus symbol is typeset by the literate table",
         not unset, repr("".join(unset)))
    import premise
    rows = premise.decls_in(
        "@[simp, grind =] theorem attr_lemma : 1 = 1 := rfl\n")
    gate("extractor indexes attribute-prefixed declarations",
         any(r[0] == "attr_lemma" for r in rows), str([r[0] for r in rows]))
    arms = premise.decls_in(
        "theorem eq_body (a b : \u2115) : a + b = b + a\n"
        "  | 0 => by simp\n"
        "  | k + 1 => by simpa using eq_body a k\n")
    gate("extractor stops at equation-compiler arms",
         bool(arms) and "=>" not in arms[0][1],
         repr(arms[0][1])[:60] if arms else "no rows")
    lo, hi = retrieval_bench.wilson(5, 10)
    gate("wilson interval brackets the point estimate",
         lo < 50.0 < hi, "%s-%s" % (lo, hi))

    def _fake(q, top=10):
        return [{"name": "Mathlib.Tactic.SolveByElim.foo"},
                {"name": "Nat.mul_one"}, {"name": "x.y"}]

    res = retrieval_bench.measure(
        "fake", _fake,
        [{"id": "t", "topic": "t", "lemma": "Nat.mul_one", "query": "q"}],
        top=2)
    gate("bench drops tactic declarations before ranking",
         res["hits"][1] == 1 and res["rows"][0]["top1"] == "Nat.mul_one",
         str(res["rows"][0]))

    # batch closure: one file per item, every attempt on its own line, the
    # gold control first. Scoring hangs on the line mapping, so that is what
    # is checked here - the closure numbers themselves are a measurement.
    import bench_close
    src, marks = bench_close.build("(n : ℕ) : n + 0 = n", "rfl",
                                   [("ladder", "by omega")])
    gate("bench_close puts the control first, one attempt per span",
         marks[0]["stage"] == "gold" and marks[-1]["end"] == src.count("\n")
         and marks[0]["start"] == 2,
         "%s vs %s" % (marks[-1]["end"], src.count("\n")))
    # a multi-line attempt that fails on its middle line must not read clean
    src2, marks2 = bench_close.build("True", "trivial",
                                     [("ladder", "by\n  exact True.intro")])
    gate("bench_close spans multi-line attempts",
         marks2[0]["end"] == 2 and marks2[1]["start"] == 3
         and marks2[1]["end"] == 4,
         str([(m["start"], m["end"]) for m in marks2]))
    gate("bench_close attributes a diagnostic to its line",
         bench_close.failed_lines("/tmp/x.lean:7:3: error: boom") == {7}
         and -1 in bench_close.failed_lines("error: no location"),
         str(bench_close.failed_lines("/tmp/x.lean:7:3: error: boom")))
    # the first version duplicated five forms by hand and lost ``rw [L]``,
    # which closes set identities simp cannot move - so both retrievers were
    # undercounted. The inventory is imported now; this is what catches a
    # silent narrowing of it.
    gate("bench_close scores the pipeline's rungs, rewrite included",
         "by rw [%s]" in bench_close.forms() and len(bench_close.forms()) >= 6,
         str(bench_close.forms()))
    # the ladder had the same drift as the forms: eight hand-copied tactics
    # while the pipeline had thirteen. Existential goals get witness rungs,
    # because a witness cannot be invented - the hole stays a metavariable.
    gate("bench_close runs the pipeline's own ladder",
         len(bench_close.ladder(" : True")) == len(tactics.LADDER),
         "%d vs %d" % (len(bench_close.ladder(" : True")),
                       len(tactics.LADDER)))
    gate("witness rungs are gated on an existential goal",
         len(tactics.rungs_for(" : \u2203 x : \u211d, x ^ 2 = 4"))
         == len(tactics.LADDER) + len(tactics.WITNESS_RUNGS)
         and len(tactics.rungs_for(" : (3 : \u211d) + 4 = 7"))
         == len(tactics.LADDER),
         str(len(tactics.rungs_for(" : \u2203 x : \u211d, x ^ 2 = 4"))))

    print("TEST-MATH-DONE fails=%d" % len(FAILS))
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
