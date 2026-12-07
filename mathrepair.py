"""Recursive proof repair: multi-candidate, multi-round reasoning with the
Lean oracle in the loop.

One item goes through R rounds. Each round samples K candidates from the
byte model (the first candidate of round 1 is greedy; the rest are top-k
sampled), wraps each continuation into a Lean file with the statement,
and asks ``leancheck`` whether it compiles. A compiling candidate ends
the item. A round where nothing compiles hands the statement, the failed
attempt and Lean's own diagnostics back to the model for the next round.

That feedback loop is the whole experiment: the model is a byte copy
engine, so a repair can only happen when the diagnostics contain text
worth copying verbatim. The loop logs every candidate (text, gate hits,
Lean verdict, seconds) so that claim is measurable rather than rhetorical.

Usage:
    python mathrepair.py [--ckpt ...] [--rounds 3] [--candidates 2]
                         [--bytes 160] [--items nat_add_zero,...]
                         [--out runs/math1] [--latex]
"""

import argparse
import json
import os
import sys
import time

import torch

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from core import decode, load_model  # noqa: E402

import latexout  # noqa: E402
import leancheck  # noqa: E402
import mathbook  # noqa: E402
import mathcomplex  # noqa: E402
import mathdata  # noqa: E402


def clean_bytes(gen):
    """Turn the gate's byte list into text: boundary markers become newlines."""
    out = []
    for b in gen:
        if b >= 256:
            out.append(10)
        elif b == 0:
            continue
        else:
            out.append(b)
    return bytes(out).decode("utf-8", "replace")


def first_paragraph(text):
    """The continuation up to the first blank line.

    The model often starts with newlines (the prompt ends on one), so they
    are stripped before the paragraph split or the attempt reads as empty.
    """
    return text.lstrip("\n").split("\n\n")[0].rstrip()


def build_prompt(item, attempt=None, errors=None):
    if attempt is None:
        return mathdata.prompt_for(item)
    return mathdata.repair_prompt(item, attempt, errors or [])


def pick_example(item, items):
    """The copy source for the one-shot condition: same topic, not itself."""
    same = [it for it in items
            if it["topic"] == item["topic"] and it["id"] != item["id"]]
    pool = same or [it for it in items if it["id"] != item["id"]]
    return pool[0] if pool else None


def sample(model, prompt, nbytes, dev, topk, temperature, seed):
    """One continuation. The prompt is UTF-8 bytes: Lean's diagnostics carry
    Unicode (→, ∧, λ), and ``ord()`` would put those above the 260-symbol
    vocabulary and crash the embedding."""
    ids = torch.tensor(list(prompt.encode("utf-8")), dtype=torch.long,
                       device=dev)
    if seed is not None:
        torch.manual_seed(seed)
    gen, hits = decode(model, ids, nbytes, topk=topk,
                       temperature=temperature)
    return first_paragraph(clean_bytes(gen)), hits


def run_item(model, item, args, dev, example=None):
    rounds = []
    attempt, errors = None, None
    example_prefix = mathdata.example_block(example)
    for r in range(1, args.rounds + 1):
        prompt = example_prefix + build_prompt(item, attempt, errors)
        attempts = []
        for k in range(args.candidates):
            topk = 0 if (r == 1 and k == 0) else args.topk
            text, hits = sample(model, prompt, args.bytes, dev, topk,
                                args.temperature,
                                seed=args.seed + 1000 * r + k)
            src = mathdata.candidate_source(item, text)
            res = leancheck.compile_lean(src, project=args.project)
            attempts.append({"k": k, "topk": topk, "hits": hits,
                             "text": text, "ok": res["ok"],
                             "errors": res["errors"][:5],
                             "seconds": round(res["seconds"], 2)})
            if res["ok"]:
                break
        done = any(a["ok"] for a in attempts)
        rounds.append({"round": r, "attempts": attempts, "ok": done})
        if done:
            break
        attempt = attempts[-1]["text"]
        errors = attempts[-1]["errors"]
    passed_round = next((rnd["round"] for rnd in rounds if rnd["ok"]), None)
    return {"id": item["id"], "rounds": rounds,
            "passed": passed_round is not None,
            "passed_round": passed_round}


def summarize(results, args):
    items = len(results)
    passed = sum(1 for r in results.values() if r["passed"])
    round1 = {i: r["rounds"][0]["ok"] for i, r in results.items()}
    r1_pass = sum(1 for v in round1.values() if v)
    total_attempts = sum(len(rnd["attempts"])
                         for r in results.values() for rnd in r["rounds"])
    total_hits = sum(a["hits"]
                     for r in results.values()
                     for rnd in r["rounds"] for a in rnd["attempts"])
    improved = sum(1 for r in results.values()
                   if r["passed"] and r["passed_round"] > 1)
    return {
        "items": items,
        "passed": passed,
        "passed_round1": r1_pass,
        "improved_by_repair": improved,
        "total_attempts": total_attempts,
        "copy_gate_hits": total_hits,
        "rounds_used": max((len(r["rounds"]) for r in results.values()),
                           default=0),
        "ckpt": args.ckpt,
        "oneshot": bool(getattr(args, "oneshot", False)),
        "corpus": args.corpus,
        "project": args.project or "core Lean",
        "rounds": args.rounds,
        "candidates": args.candidates,
        "bytes": args.bytes,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ckpt", default="/data/ornith-byte/rebar8_v7.pt")
    ap.add_argument("--dev", default=None,
                    help="cpu or cuda; default = whatever is free")
    ap.add_argument("--rounds", type=int, default=3)
    ap.add_argument("--candidates", type=int, default=2)
    ap.add_argument("--bytes", type=int, default=160)
    ap.add_argument("--topk", type=int, default=8)
    ap.add_argument("--temperature", type=float, default=0.9)
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--items", default="")
    ap.add_argument("--corpus", default="math",
                    choices=["math", "book", "complex"],
                    help="the core corpus, the book one, or the Mathlib tier")
    ap.add_argument("--project", default=None,
                    help="a lake project (e.g. /tmp/mathlib4) for imports")
    ap.add_argument("--out", default="runs/math1")
    ap.add_argument("--oneshot", action="store_true",
                    help="put a worked example in front of each task")
    ap.add_argument("--latex", action="store_true")
    args = ap.parse_args()

    if args.corpus == "book":
        items = mathbook.LEAN_ITEMS
    elif args.corpus == "complex":
        items = mathcomplex.items()
    else:
        items = mathdata.ITEMS
    if args.items:
        want = set(args.items.split(","))
        items = [it for it in items if it["id"] in want]

    model, _ck = load_model(args.ckpt, dev=args.dev)
    dev = next(model.parameters()).device
    os.makedirs(args.out, exist_ok=True)

    t0 = time.time()
    results = {}
    with open(os.path.join(args.out, "results.jsonl"), "w") as log:
        for item in items:
            example = pick_example(item, items) if args.oneshot else None
            r = run_item(model, item, args, dev, example)
            results[item["id"]] = r
            log.write(json.dumps({"item": item["id"],
                                  "passed": r["passed"],
                                  "passed_round": r["passed_round"],
                                  "rounds": len(r["rounds"])}) + "\n")
            print("%-16s %-6s round %s" % (
                item["id"], "PASS" if r["passed"] else "fail",
                r["passed_round"] or "-"), flush=True)
    elapsed = time.time() - t0

    summary = summarize(results, args)
    summary["seconds"] = round(elapsed, 1)
    with open(os.path.join(args.out, "summary.json"), "w") as fh:
        json.dump(summary, fh, indent=2)
    print("MATHREPAIR-DONE " + json.dumps(summary))

    if args.latex:
        path = latexout.render_report(
            items, results, summary, os.path.join(args.out, "report.tex"))
        print("LATEX %s" % path)
    return 0 if summary["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
