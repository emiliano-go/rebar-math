"""The model writes pseudocode; the translator writes Lean; the compiler judges.

The branch's division of labour is uncomfortable. Search works: the tactic
ladder closes 27/28 of one corpus, the hybrid closes the lemma-application
residue, and the model closes nothing in any configuration - 0/81, 0/6, 0/36 -
across four corpora and a repair loop. The literature (2210.12283, 2306.15626,
2610.11605) answers that by giving the model a smaller job than writing a
proof: write a sketch, or name a premise, or emit one short tactic, and let
search and the compiler do the rest.

This is that job, in its smallest form. ``corpus/rungpairs.py`` cuts Mathlib's
proofs down to one word per declaration - the rung its proof starts with, from
a closed vocabulary of ten. The model's whole output here is that word. A
translator turns the word into a tactic and Lean judges it, so nothing the model
writes can be a syntax error: it cannot write syntax.

The measurement is not "did it prove it" - the ladder does the proving - but
**how many Lean calls it takes to close a goal**, which is what a search
budget is made of:

    ladder   a fixed order, run rung by rung over the unclosed remainder
    model    the model's one word, translated, one call
    residue  the declarations the first rung does not close, which is the
             only place a ranking model can earn anything

A model that agrees with the ladder's order on the residue saves nothing and
is honestly useless. A model that beats the order on the residue has found the
one job at this scale that is ranking rather than generation.

Usage:
    python rungpick.py [--ckpt PATH] [--n 240] [--out research/results/rungpick]
"""

import argparse
import json
import os
import random
import re
import subprocess
import sys
import time

import torch

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "corpus"))
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))

from core import decode, load_model  # noqa: E402
from rebar_paths import ckpt as default_ckpt, mathlib_project  # noqa: E402
import rungpairs  # noqa: E402

#: Fixed order, most frequent first: the baseline any ranking must beat.
ORDER = ["SIMP", "GRIND", "RFL", "AESOP", "DECIDE", "NORMNUM", "LINARITH",
         "RING", "POSITIVITY", "OMEGA"]

ATTR_RE = re.compile(r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*")
MOD_RE = re.compile(r"^(?:private|protected|noncomputable|partial|unsafe)\s+")
DECL_RE = re.compile(r"^((?:theorem|lemma)\s+)[\w'.]+")
ERR_RE = re.compile(r":(\d+):\d+:\s*(?:error|warning):", re.M)


def emit(items, tactic_of):
    """One Lean file, one line per declaration, and the line each sits on.

    Attributes are stripped and the name is replaced: a re-declared Mathlib
    name is an error, and a stray ``@[simp]`` on a renamed copy would change
    what the *next* declaration's ``simp`` can see. Namespaces are restored
    because most Mathlib statements are written inside one.
    """
    lines = ["import Mathlib", "set_option maxHeartbeats 4000", ""]
    where, spans = {}, []
    for k, it in enumerate(items):
        for ns in it["ns"]:
            lines.append("namespace %s" % ns)
        sig = ATTR_RE.sub("", it["sig"])
        sig = MOD_RE.sub("", sig)
        sig = DECL_RE.sub(r"\1rungpick_%d" % k, sig, count=1)
        lines.append("%s := by %s" % (sig, tactic_of[it["i"]]))
        where[len(lines)] = k
        spans.append(len(lines))
        for name in reversed(it["ns"]):
            lines.append("end %s" % name)
    return "\n".join(lines) + "\n", where


def compile_lines(src, project, timeout):
    """Compile and return the set of declaration indices that failed.

    The file is written inside the project so imports resolve the way ``lake
    env lean`` expects, and removed afterwards.
    """
    path = os.path.join(project, ".rungpick_tmp.lean")
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(src)
    lake = os.path.expanduser("~/.elan/bin/lake")
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env.get("PATH", "")
    t0 = time.time()
    try:
        r = subprocess.run([lake, "env", "lean", path], cwd=project,
                           capture_output=True, text=True, timeout=timeout,
                           env=env)
        out = (r.stdout or "") + (r.stderr or "")
    except subprocess.TimeoutExpired:
        return None, time.time() - t0, ["timeout"]
    finally:
        try:
            os.unlink(path)
        except OSError:
            pass
    return {int(m) for m in ERR_RE.findall(out)}, time.time() - t0, out


def close_set(items, tactic_of, project, timeout):
    """Which of these declarations compile with the given tactic each."""
    src, where = emit(items, tactic_of)
    bad, secs, out = compile_lines(src, project, timeout)
    if bad is None:
        return set(), secs
    # A line with an error marks its declaration; anything unreported passed.
    failed = {where[ln] for ln in bad if ln in where}
    # Errors attributed to a namespace line or a stray line still belong to
    # the nearest preceding declaration.
    for ln in bad:
        if ln in where:
            continue
        below = [l for l in sorted(where) if l <= ln]
        if below:
            failed.add(where[below[-1]])
    return {it["i"] for k, it in enumerate(items) if k not in failed}, secs


def clean_bytes(gen):
    return bytes((b if b < 256 else 10) for b in gen if b != 0)


def sample_word(model, prompt, dev, nbytes=12):
    """The model's one word: greedy, first token-shaped run of capitals."""
    ids = torch.tensor(list(prompt.encode("utf-8")), dtype=torch.long,
                       device=dev)
    gen, hits = decode(model, ids, nbytes, topk=0, temperature=0.9)
    text = clean_bytes(gen).decode("utf-8", "replace")
    m = re.search(r"[A-Z][A-Z_]{1,12}", text)
    return (m.group(0) if m else ""), hits, text.strip()[:20]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ckpt", default=None)
    ap.add_argument("--items", default="/data/ornith-byte/rungpairs/items.jsonl")
    ap.add_argument("--n", type=int, default=120, help="per stratum")
    ap.add_argument("--rungs", default=",".join(ORDER),
                    help="ladder order; a prefix of it is a cheaper smoke run")
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--timeout", type=int, default=420)
    ap.add_argument("--project", default=None)
    ap.add_argument("--out", default="research/results/rungpick")
    a = ap.parse_args()

    project = a.project or mathlib_project()
    ck = a.ckpt or default_ckpt()
    os.makedirs(a.out, exist_ok=True)

    rows = [json.loads(line) for line in open(a.items, encoding="utf-8")]
    val = [it for it in rows if rungpairs.bucket(it["file"]) < rungpairs.VAL_PCT]
    rng = random.Random(a.seed)
    easy = [it for it in val if it["rung"] == "SIMP"]
    tail = [it for it in val if it["rung"] != "SIMP"]
    picked = (rng.sample(easy, min(a.n, len(easy)))
              + rng.sample(tail, min(a.n, len(tail))))
    picked.sort(key=lambda it: (it["file"], it["name"]))
    print("ITEMS val=%d easy=%d tail=%d picked=%d project=%s"
          % (len(val), len(easy), len(tail), len(picked), project), flush=True)

    # ---- ladder: fixed order over the unclosed remainder
    order = [r for r in a.rungs.split(",") if r]
    cost, secs, remaining = {}, {}, [it for it in picked]
    for pos, rung in enumerate(order, 1):
        if not remaining:
            break
        tactic = {it["i"]: rungpairs.RUNGS[rung] for it in remaining}
        closed, spent = close_set(remaining, tactic, project, a.timeout)
        secs[rung] = round(spent, 1)
        for it in remaining:
            if it["i"] in closed:
                cost[it["i"]] = pos
        remaining = [it for it in remaining if it["i"] not in closed]
        print("LADDER %-11s closed %3d, %3d left, %.0fs"
              % (rung, len(closed), len(remaining), spent), flush=True)

    closed_all = len(cost)
    residue = [it for it in picked if cost.get(it["i"], 99) >= 2]
    print("LADDER done: %d/%d closeable, residue %d, mean cost %.2f"
          % (closed_all, len(picked), len(residue),
             sum(cost.values()) / max(1, closed_all)), flush=True)

    # ---- model: one word per declaration
    model, _ = load_model(ck)
    dev = next(model.parameters()).device
    words, hits = {}, 0
    t0 = time.time()
    for k, it in enumerate(picked):
        word, h, raw = sample_word(model, "GOAL %s\nTAC " % it["sig"], dev)
        words[it["i"]] = (word, raw, h)
        hits += h
        if (k + 1) % 40 == 0:
            print("MODEL %d/%d %.0fs" % (k + 1, len(picked), time.time() - t0),
                  flush=True)
    valid = [it for it in picked if words[it["i"]][0] in rungpairs.RUNGS]
    print("MODEL tokens: %d/%d in vocabulary, %d copy-gate hits, %.0fs"
          % (len(valid), len(picked), hits, time.time() - t0), flush=True)

    model_closed, spent = close_set(
        valid, {it["i"]: rungpairs.RUNGS[words[it["i"]][0]] for it in valid},
        project, a.timeout)
    print("MODEL closed %d/%d in one call (%.0fs)"
          % (len(model_closed), len(valid), spent), flush=True)

    # ---- ledger
    def cost_of(it):
        m = 1 if it["i"] in model_closed else 1 + cost.get(it["i"], 10)
        return m

    for it in picked:
        word, raw, _ = words[it["i"]]
        it["model_word"] = word
        it["model_raw"] = raw
        it["model_closed"] = it["i"] in model_closed
        it["ladder_cost"] = cost.get(it["i"])
        it["model_cost"] = cost_of(it)

    def stats(group, name):
        n = len(group)
        if not n:
            return {}
        solvable = [it for it in group if it["ladder_cost"]]
        return {
            "name": name, "n": n, "solvable": len(solvable),
            "model_hit": sum(1 for it in group if it["model_closed"]),
            "ladder_mean": (sum(it["ladder_cost"] for it in solvable)
                            / len(solvable)) if solvable else None,
            "model_mean": (sum(it["model_cost"] for it in solvable)
                           / len(solvable)) if solvable else None,
            "agree_with_label": sum(1 for it in group
                                    if it["model_word"] == it["rung"]),
        }

    summary = {
        "ckpt": ck, "n": len(picked), "closeable": closed_all,
        "residue": len(residue), "compile_seconds": secs,
        "tokens_in_vocab": len(valid), "copy_hits": hits,
        "model_one_call": len(model_closed),
        "strata": [stats(picked, "all"), stats(residue, "residue")],
        "ladder_order": order,
    }
    with open(os.path.join(a.out, "results.jsonl"), "w", encoding="utf-8") as fh:
        for it in picked:
            fh.write(json.dumps(it, ensure_ascii=False) + "\n")
    with open(os.path.join(a.out, "summary.json"), "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2)
    for s in summary["strata"]:
        if s:
            print("STRATUM %-8s n=%-4d solvable=%-4d model-hit=%-4d "
                  "ladder=%.2f model=%.2f agree=%d"
                  % (s["name"], s["n"], s["solvable"], s["model_hit"],
                     s["ladder_mean"] or 0, s["model_mean"] or 0,
                     s["agree_with_label"]), flush=True)
    print("RUNG-DONE %s" % json.dumps(
        {k: v for k, v in summary.items() if k != "strata"}), flush=True)


if __name__ == "__main__":
    main()
