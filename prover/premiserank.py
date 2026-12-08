"""Does the name that closes the goal arrive from retrieval, or from nowhere?

The rung measurement left a residue and a description of it: of the eight
held-out declarations a single rung could close, four are ``by grind`` and four
hand ``simp`` a lemma *name*. A rung cannot invent a name and a translator
cannot either, so the question is whether retrieval supplies it. ReProver
(arXiv 2306.15626) says that is the bottleneck; this measures it on our own
corpus instead of quoting it.

Three numbers, kept apart because they fail for different reasons:

``coverage``  the gold name is in the index at all. A name the proof needed
              that is not a library declaration - a local hypothesis ``hS``, a
              definition from the same file - cannot be retrieved, and calling
              that a retrieval failure would send the next experiment after a
              capability nobody has.
``recall@k``  retrieval puts a gold name in its top k. This is the measuring
              stick ReProver uses.
``closure``   ``simp [<top k>]`` closes the goal, against ``simp [<gold>]`` as
              the ceiling and ``simp`` alone as the floor. A name that ranks
              but does not close is a ranking success and a proof failure.

The closure arm replays each declaration inside its file's ``variable`` block
and namespace. Without them the free names implicit-bind and Lean proves a
different theorem - measured on the residue, where the statements did not
elaborate at all.

Usage:
    python premiserank.py --stage recall [--n 150] [--top 10]
    python premiserank.py --stage close  [--close-n 120] [--top 5]
"""

import argparse
import json
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))

import leancheck  # noqa: E402
import premise  # noqa: E402

ITEMS = os.environ.get("REBAR_PREMISEPAIRS",
                       "/data/ornith-byte/premisepairs/items.jsonl")
ERR_RE = re.compile(r"^(?P<file>.*?):(?P<line>\d+):\d+: error: (?P<msg>.*)$",
                    re.M)
DECL_HEAD_RE = re.compile(
    r"^[ \t]*(?:@\[[^\n]*\][ \t]*)*"
    r"(?:(?:private|protected|noncomputable|partial|unsafe)[ \t]+)*"
    r"(?:theorem|lemma)[ \t]+([\w'.]+)")


def load_items(path=ITEMS):
    with open(path, encoding="utf-8") as fh:
        return [json.loads(line) for line in fh]


def last(name):
    return name.rsplit(".", 1)[-1]


def index_names(data):
    """Every qualified name in the index, and its last component."""
    by_last = {}
    for row in data["decls"]:
        name = row[0]
        by_last.setdefault(last(name), []).append(name)
    return by_last


def same(a, b):
    """Two names denote the lemma: equal, or one is the other's suffix."""
    return (a == b or a.endswith("." + b) or b.endswith("." + a))


def local_gold(it):
    """Gold names that are hypotheses of the goal, not library lemmas.

    ``simp [hS]`` hands over a binder. Retrieval cannot find it and should not
    be asked to; separating the two is the point of the coverage column.
    """
    out = []
    for name in it["gold"]:
        if re.search(r"[({\[]\s*%s\s*[:)]" % re.escape(name), it["sig"]):
            out.append(name)
    return out


def best_index_name(name, by_last):
    """The qualified form of ``name`` if the index holds exactly one candidate."""
    if name in by_last:
        return name
    cands = by_last.get(last(name)) or []
    exact = [c for c in cands if same(c, name)]
    if len(exact) == 1:
        return exact[0]
    return exact[0] if exact else (cands[0] if len(cands) == 1 else None)


def gold_rank(stmt, golds):
    """Rank of the first gold name in the full retrieval order, or None.

    ``premise.retrieve`` returns the top k, but the number that decides
    whether a reranker can help is where the gold name sits in the whole
    order: a name at rank 300 is inside a candidate set, a name at rank
    3000 is not. Computing the rank needs one full pass, so that is what
    this does instead of asking for a k large enough to contain it.
    """
    q = premise.tokens(stmt)
    scored = []
    for row in data_decls():
        s = premise.score(q, set(row[2].split()), DATA["df"], DATA["n"])
        if s > 0:
            scored.append((s, row[0]))
    scored.sort(key=lambda kv: -kv[0])
    seen = set()
    for pos, (_, name) in enumerate(scored, start=1):
        if name in seen:
            continue
        seen.add(name)
        if any(same(name, g) for g in golds):
            return pos
    return None


def data_decls():
    return DATA["decls"]


def stage_recall(items, data, n, top, seed=7):
    """Coverage, full rank of the gold premise, and recall@k of the top k."""
    global DATA
    DATA = data
    held = [it for it in items if it["held_out"]]
    rng = random.Random(seed)
    sample = held if len(held) <= n else rng.sample(held, n)
    by_last = index_names(data)
    ks = [1, 3, 5, top]
    hits = {k: 0 for k in ks}
    covered = local_only = ranked = 0
    ranks = []
    rows = []
    for it in sample:
        loc = local_gold(it)
        lib = [g for g in it["gold"] if g not in loc]
        if not lib:
            local_only += 1
            continue
        in_index = [g for g in (best_index_name(x, by_last) for x in lib) if g]
        if in_index:
            covered += 1
            r = gold_rank(it["goal"], in_index)
            if r:
                ranked += 1
                ranks.append(r)
                for k in ks:
                    if r <= k:
                        hits[k] += 1
            rows.append({"i": it["i"], "gold": it["gold"], "local": loc,
                         "in_index": in_index, "rank": r})
    ranks.sort()
    with_lib = len(sample) - local_only
    return {"n": len(sample), "with_library_gold": with_lib,
            "local_gold_only": local_only, "covered": covered,
            "ranked": ranked,
            "median_rank": ranks[len(ranks) // 2] if ranks else None,
            "rank_within": {str(k): sum(1 for r in ranks if r <= k)
                            for k in (5, 10, 50, 200, 1000)},
            "recall@k": {str(k): hits[k] for k in ks},
            "recall_of_ranked": {
                str(k): (round(hits[k] / float(ranked), 4) if ranked else 0.0)
                for k in ks},
            "ks": ks, "rows": rows}


def rename(sig, new):
    return DECL_HEAD_RE.sub(lambda m: m.group(0).replace(m.group(1), new,
                                                        1), sig)


BRACKET_RE = re.compile(r"\[[^\]]*\]")


def with_names(head, names):
    """The proof as written, with its name list replaced.

    Everything else is kept: the tactic word, ``only``, ``using hq``, ``at *``.
    Swapping only the list is what makes this a measurement of the names rather
    than of a different proof. An empty list removes the brackets rather than
    writing ``simp []``, so a caller that has no names gets the floor and not a
    syntax the length gate would have to special-case.
    """
    if not names:
        return BRACKET_RE.sub("", head, count=1).strip() if BRACKET_RE.search(head) else head
    new = "[%s]" % ", ".join(names)
    if BRACKET_RE.search(head):
        return BRACKET_RE.sub(lambda m: new, head, count=1)
    m = re.match(r"by\s+\S+", head)
    return head[:m.end()] + " " + new + head[m.end():] if m else head + " " + new


def bare(head):
    """The tactic with no name list and nothing else - the floor."""
    m = re.match(r"by\s+(\S+)", head)
    t = m.group(1) if m else "simp"
    return "by simp" if t.startswith("simp") else "by " + t


def lean_arm(items, tactic_of, project, timeout, tag):
    """Compile every item with its proof in one file; per-item pass/fail.

    One file per arm, because the alternative is one Lean process per
    declaration and Mathlib's import dominates: 120 declarations share one
    import. Each item is wrapped in its own section with its file's variables
    and namespace, so a declaration cannot see its neighbour's binders.
    """
    lines = ["import Mathlib", "set_option maxHeartbeats 40000", ""]
    spans = []
    for k, it in enumerate(items):
        start = len(lines) + 1
        lines.append("section")
        for v in it["vars"]:
            lines.append("  " + v.strip())
        for part in it["ns"]:
            lines.append("  namespace " + part)
        lines.append("  " + rename(it["sig"], "rp_%d" % k)
                     + " := " + tactic_of(it))
        for part in reversed(it["ns"]):
            lines.append("  end " + part)
        lines.append("end")
        spans.append((start, len(lines), k))
    src = "\n".join(lines) + "\n"
    out = leancheck.compile_lean(src, timeout=timeout, project=project)
    bad = set()
    kinds = {}
    for m in ERR_RE.finditer(out.get("raw") or ""):
        line = int(m.group("line"))
        msg = m.group("msg")
        kind = ("unsolved" if "unsolved goals" in msg
                else "unknown-name" if "unknown" in msg
                else "syntax" if ("unexpected" in msg or "invalid" in msg
                                  or "expected" in msg)
                else "other")
        kinds[kind] = kinds.get(kind, 0) + 1
        for start, end, k in spans:
            if start <= line <= end:
                bad.add(k)
                break
    return {"tag": tag, "items": len(items), "ok": out.get("ok"),
            "errors": len(out.get("errors") or []), "kinds": kinds,
            "closed": len(items) - len(bad), "bad": bad,
            "seconds": round(out.get("seconds") or 0.0, 1)}


def stage_close(items, data, close_n, top, project, timeout, seed=11):
    """Closure with retrieved names, against gold as ceiling and none as floor.

    Only declarations whose gold names are all *library* lemmas are measured.
    A name that is a hypothesis - ``simp [hS]`` - needs no retrieval at all:
    the binder carries it and bare ``simp`` uses hypotheses by default, so
    such a goal is closed with no name and would read as retrieval succeeding
    at something. That confound is what the first run of this stage measured
    (floor 25 of 60), and excluding it is the difference between the two
    numbers, not a change of subject.
    """
    by_last = index_names(data)
    held = [it for it in items if it["held_out"]]
    cand = []
    for it in held:
        if local_gold(it):
            continue
        qualified = [best_index_name(g, by_last) for g in it["gold"]]
        qualified = [q for q in qualified if q]
        if not qualified:
            continue
        cand.append(dict(it, gold_qualified=qualified))
    rng = random.Random(seed)
    if len(cand) > close_n:
        cand = rng.sample(cand, close_n)
    # Retrieval is a full pass over the index per goal, so it runs on the
    # sample and not on every candidate: 2,500 goals is 2,500 full passes.
    for it in cand:
        it["retrieved"] = [r["name"] for r in
                           premise.retrieve(data, it["goal"], top=top)]
    arms = {}
    arms["written"] = lean_arm(cand, lambda it: it["head"],
                               project, timeout, "written")
    arms["swapped"] = lean_arm(
        cand, lambda it: with_names(it["head"], it["retrieved"]),
        project, timeout, "swapped")
    arms["bare"] = lean_arm(cand, lambda it: bare(it["head"]),
                            project, timeout, "bare")
    every = set(range(len(cand)))
    ceiling = every - arms["written"]["bad"]
    floor = every - arms["bare"]["bad"]
    got = every - arms["swapped"]["bad"]
    residue = every - floor
    return {"n": len(cand), "written": len(ceiling), "bare": len(floor),
            "swapped": len(got),
            "swapped_of_written": len(got & ceiling),
            "residue": len(residue),
            "written_in_residue": len(ceiling & residue),
            "swapped_in_residue": len(got & residue),
            "arms": {k: {kk: vv for kk, vv in v.items() if kk != "bad"}
                     for k, v in arms.items()},
            "rows": [{"i": it["i"], "gold": it["gold_qualified"],
                      "retrieved": it["retrieved"],
                      "written_closes": k in ceiling,
                      "bare_closes": k in floor,
                      "swapped_closes": k in got}
                     for k, it in enumerate(cand)]}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--stage", default="recall",
                    help="recall, close, or both")
    ap.add_argument("--items", default=ITEMS)
    ap.add_argument("--n", type=int, default=150)
    ap.add_argument("--close-n", type=int, default=120)
    ap.add_argument("--top", type=int, default=5)
    ap.add_argument("--timeout", type=int, default=900)
    ap.add_argument("--out", default="")
    a = ap.parse_args()

    data = premise.load()
    if data is None:
        print("no premise index; run prover/premise.py --build", file=sys.stderr)
        return 2
    items = load_items(a.items)
    result = {}
    if a.stage in ("recall", "both"):
        r = stage_recall(items, data, a.n, max(a.top, 10))
        result["recall"] = {k: v for k, v in r.items() if k != "rows"}
        print("PREMISE-RECALL n=%d library_gold=%d local_only=%d covered=%d"
              % (r["n"], r["with_library_gold"], r["local_gold_only"],
                 r["covered"]))
        print("  ranked=%d median_rank=%s within=%s"
              % (r["ranked"], r["median_rank"], json.dumps(r["rank_within"])))
        print("  recall_of_ranked %s" % json.dumps(r["recall_of_ranked"]))
    if a.stage in ("close", "both"):
        project = leancheck.default_project()
        c = stage_close(items, data, a.close_n, a.top, project, a.timeout)
        result["close"] = {k: v for k, v in c.items() if k != "rows"}
        print("PREMISE-CLOSE n=%d written=%d bare=%d swapped=%d"
              % (c["n"], c["written"], c["bare"], c["swapped"]))
        print("  residue=%d written_in_residue=%d swapped_in_residue=%d"
              % (c["residue"], c["written_in_residue"],
                 c["swapped_in_residue"]))
    if a.out:
        with open(a.out, "w", encoding="utf-8") as fh:
            json.dump(result, fh, indent=1)
        print("WROTE %s" % a.out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
