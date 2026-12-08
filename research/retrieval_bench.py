"""Measure both retrievers on the verified bench, with a denominator.

One pool (176,459 Mathlib declarations), two scorers, the same query text:
the goal statement with its declaration header stripped, which is what the
hybrid hands the retriever at run time. Recall@k of the gold lemma name,
plus a Wilson interval on @5 so a difference of one item is not read as a
difference of score - which is the mistake the 8-statement eval invited.

Usage:
    python retrieval_bench.py                    # both, static encoder
    python retrieval_bench.py --backend lexical
    python retrieval_bench.py --embed-vec /tmp/emb_full.npy
"""

import argparse
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "corpus"))
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))
sys.path.insert(0, os.path.join(HERE, os.pardir, "prover"))

KS = (1, 3, 5, 10)
# Tactic and metaprogramming declarations are theorems in the source and
# pollute the pool: for `n * 1 = n` the static encoder returned
# `Rat.natCast_div_self` and `Cardinal.continuum_add_nat`, and for
# `a + b + c = a + (b + c)` it returned `Mathlib.Tactic.Algebra.add_assoc_rev`
# ahead of `Nat.add_assoc`. An agent cannot apply any of those, so they are
# not premises.
DROP = ("Mathlib.Tactic.", "Mathlib.Meta.", "Mathlib.Lean.", "Mathlib.Util.")


def wilson(k, n, z=1.96):
    """95% interval for k hits out of n, so one item is not over-read."""
    if n == 0:
        return (0.0, 0.0)
    p = k / n
    d = 1 + z * z / n
    centre = (p + z * z / (2 * n)) / d
    half = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return (round(100 * max(0.0, centre - half), 1),
            round(100 * min(1.0, centre + half), 1))


def parse(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("--backend", choices=["lexical", "embed", "both"],
                    default="both")
    ap.add_argument("--top", type=int, default=max(KS))
    ap.add_argument("--mode", default="cosine",
                    help="lexical scoring mode (cosine or coverage)")
    ap.add_argument("--embed-vec", default="")
    ap.add_argument("--embed-names", default="")
    ap.add_argument("--embed-backend", default="static",
                    choices=["static", "transformer"])
    ap.add_argument("--json", default=os.path.join(
        os.path.dirname(HERE), "research", "results", "retrieval_bench.json"))
    return ap.parse_args(argv)


def load_lexical():
    import premise
    data = premise.load()
    if data is None:
        raise SystemExit("no lexical index: python premise.py --build")
    return data


def load_embed():
    import premise_emb
    data = premise_emb.load()
    if data is None:
        raise SystemExit("no embedding index: python premise_emb.py --build")
    return data


def measure(name, retrieve, items, top, mode=None):
    """Rank of the gold lemma for every item; recall@k from the ranks.

    Two numbers, because they answer different questions. ``rank`` is the
    gold name itself. ``family`` is the same lemma under another namespace -
    ``mul_one`` for ``Nat.mul_one``, ``hasDerivAt_id'`` for
    ``hasDerivAt_id`` - which a rung template closes just as well, but which
    only a compile can confirm. Family is a proxy, labelled as one.
    """
    ranks, fam, rows = [], [], []
    for item in items:
        got = retrieve(item["query"], top=top + len(DROP) * 4)
        names = [r["name"] for r in got
                 if not any(r["name"].startswith(p) for p in DROP)][:top]
        rank = names.index(item["lemma"]) + 1 if item["lemma"] in names else None
        tail = item["lemma"].split(".")[-1]
        frank = next((i + 1 for i, n in enumerate(names)
                      if n.split(".")[-1] == tail), None)
        ranks.append(rank)
        fam.append(frank)
        rows.append({"id": item["id"], "topic": item["topic"],
                     "lemma": item["lemma"], "rank": rank, "family": frank,
                     "top1": names[0] if names else None})
    hits = {k: sum(1 for r in ranks if r is not None and r <= k) for k in KS}
    fam_hits = {k: sum(1 for r in fam if r is not None and r <= k) for k in KS}
    n = len(items)
    lo, hi = wilson(hits[5], n)
    flo, fhi = wilson(fam_hits[5], n)
    topics, topics_fam = {}, {}
    for r in rows:
        t = topics.setdefault(r["topic"], [0, 0])
        t[1] += 1
        if r["rank"] is not None and r["rank"] <= 5:
            t[0] += 1
        f = topics_fam.setdefault(r["topic"], [0, 0])
        f[1] += 1
        if r["family"] is not None and r["family"] <= 5:
            f[0] += 1
    return {"name": name, "n": n, "hits": hits, "family_hits": fam_hits,
            "at5_ci": [lo, hi], "family_at5_ci": [flo, fhi],
            "ranks": ranks, "family_ranks": fam, "rows": rows,
            "topics": {k: "%d/%d" % (v[0], v[1]) for k, v in sorted(topics.items())},
            "topics_family": {k: "%d/%d" % (v[0], v[1])
                              for k, v in sorted(topics_fam.items())}}


def main(argv=None):
    args = parse(argv or sys.argv[1:])
    # premise_emb reads its paths at import time, so settle them first.
    if args.embed_vec:
        os.environ["REBAR_PREMISE_EMB"] = args.embed_vec
    if args.embed_names:
        os.environ["REBAR_PREMISE_EMB_NAMES"] = args.embed_names
    os.environ["REBAR_EMB_BACKEND"] = args.embed_backend

    import mathbench
    import premise_emb

    items = []
    for item in mathbench.items():
        row = dict(item)
        row["query"] = premise_emb.goal_text(item["statement"])
        items.append(row)
    if not items:
        raise SystemExit("no verified bench: python mathbench.py --verify")
    print("bench: %d verified items" % len(items), flush=True)

    results = []
    if args.backend in ("lexical", "both"):
        import premise
        lex = load_lexical()
        results.append(measure(
            "lexical idf (%s)" % args.mode,
            lambda q, top: premise.retrieve(lex, q, top=top, mode=args.mode),
            items, args.top))
        results[-1]["pool"] = len(lex["decls"])
    if args.backend in ("embed", "both"):
        emb = load_embed()
        results.append(measure(
            "static encoder (%s)" % args.embed_backend,
            lambda q, top: premise_emb.retrieve(emb, q, top=top),
            items, args.top))
        results[-1]["pool"] = len(emb["names"])
    if results:
        print("pool: %s declarations"
              % ", ".join(str(r.get("pool", "?")) for r in results), flush=True)

    head = "%-26s %3s %8s %8s %8s %8s   %s" % (
        "retriever / gold name", "n", "@1", "@3", "@5", "@10", "@5 95% CI")
    print(head)
    print("-" * len(head))
    for r in results:
        cells = " ".join("%8s" % ("%d/%d" % (r["hits"][k], r["n"])) for k in KS)
        print("%-26s %3d %s   %s-%s%%" % (
            r["name"], r["n"], cells, r["at5_ci"][0], r["at5_ci"][1]))
        fcells = " ".join("%8s" % ("%d/%d" % (r["family_hits"][k], r["n"]))
                          for k in KS)
        print("%-26s %3d %s   %s-%s%%  (same lemma, any namespace)" % (
            "  same lemma, family", r["n"], fcells,
            r["family_at5_ci"][0], r["family_at5_ci"][1]))
    for r in results:
        print("  %-22s gold @5 by topic: %s" % (r["name"], r["topics"]))
        print("  %-22s family @5   by topic: %s" % ("", r["topics_family"]))

    if len(results) == 2:
        for label, key in (("gold", "ranks"), ("family", "family_ranks")):
            a, b = results[0][key], results[1][key]
            either = sum(1 for x, y in zip(a, b)
                         if (x is not None and x <= 5) or (y is not None and y <= 5))
            print("  union @5, %s (either retriever): %d/%d"
                  % (label, either, len(items)))

    os.makedirs(os.path.dirname(args.json), exist_ok=True)
    with open(args.json, "w") as fh:
        json.dump({"n": len(items), "results": results}, fh, indent=1)
    print("wrote %s" % os.path.relpath(args.json))
    return 0


if __name__ == "__main__":
    sys.exit(main())
