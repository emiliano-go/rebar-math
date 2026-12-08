"""How the model writes Lean, graded by the compiler rather than passed/failed.

The repair loop records one bit per attempt, ``compiles``, and the branch's
answer on an untrained model was 0 of 81. A zero is uninformative about the
step before it: whether the model wrote nothing, wrote text the parser rejects,
wrote text the parser accepts and the elaborator rejects, or compiled a proof
that turned out to be trivial. Those are different failures and they tell
apart "has not learned Lean" from "has learned Lean and cannot yet prove
anything".

``lean`` reports a parse error and stops parsing that command, so an attempt
whose diagnostics match the parser's vocabulary is a syntax failure even when
later errors follow. Everything the parser accepts and the elaborator refuses
lands in ``elaboration``: that is the class that means the model is writing
Lean and not proving theorems, and it is the class the corpus pass should move.

Run: python prover/leanwrite.py [--ckpt ...] [--corpus math] [--candidates 3]
"""

import argparse
import json
import os
import re
import sys
import time

import torch

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, os.pardir, "corpus"))
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))
from core import decode, load_model  # noqa: E402
from rebar_paths import ckpt  # noqa: E402

import leancheck  # noqa: E402
import mathbook  # noqa: E402
import mathdata  # noqa: E402
from mathrepair import clean_bytes, first_paragraph  # noqa: E402

# What the Lean parser says when it cannot read the text at all.
SYNTAX_RE = re.compile(
    r"unexpected token|expected tactic|expected term|expected command|"
    r"invalid syntax|unexpected end of input|unterminated|"
    r"cannot parse|expected ':=|unknown parser", re.I)

# The surface of the language: present in an attempt means it wrote Lean.
LEAN_WORDS = ("by", "omega", "simp", "rfl", "decide", "intro", "exact",
              "rw", "apply", "constructor", "cases", "induction", "norm_num",
              "grind", "ring", "positivity", "have", "fun", "theorem")


def classify(text, res):
    """One attempt into empty / syntax / elaboration / compiles."""
    if not text.strip():
        return "empty"
    if SYNTAX_RE.search(" ".join(res["errors"])):
        return "syntax"
    return "compiles" if res["ok"] else "elaboration"


def keywords(text):
    words = set(re.findall(r"[A-Za-z_][A-Za-z_0-9]*", text))
    return [w for w in LEAN_WORDS if w in words]


def sample(model, prompt, nbytes, dev, topk, temperature, seed):
    """One continuation, extracted the way the repair loop extracts it."""
    ids = torch.tensor(list(prompt.encode("utf-8")), dtype=torch.long,
                       device=dev)
    if seed is not None:
        torch.manual_seed(seed)
    gen, hits = decode(model, ids, nbytes, topk=topk,
                       temperature=temperature)
    return first_paragraph(clean_bytes(gen)), hits


def run(model, items, args, dev):
    rows = []
    for item in items:
        prompt = mathdata.prompt_for(item)
        attempts = []
        for k in range(args.candidates):
            topk = 0 if k == 0 else args.topk
            text, hits = sample(model, prompt, args.bytes, dev, topk,
                                args.temperature, seed=args.seed + k)
            src = mathdata.candidate_source(item, text)
            res = leancheck.compile_lean(src)
            attempts.append({"text": text,
                             "class": classify(text, res),
                             "ok": res["ok"],
                             "errors": [e[:160] for e in res["errors"][:3]],
                             "hits": hits,
                             "keywords": keywords(text)})
        classes = [a["class"] for a in attempts]
        rows.append({"item": item["id"], "classes": classes,
                     "attempts": attempts})
        print("%-18s %s" % (item["id"], " ".join(classes)), flush=True)
    return rows


def summarize(rows, args):
    classes = {}
    for r in rows:
        for a in r["attempts"]:
            classes[a["class"]] = classes.get(a["class"], 0) + 1
    total = sum(classes.values())
    with_words = sum(1 for r in rows for a in r["attempts"] if a["keywords"])
    chars = [len(a["text"]) for r in rows for a in r["attempts"]]
    items_any = sum(1 for r in rows
                    if any(c in ("elaboration", "compiles") for c in r["classes"]))
    return {"ckpt": args.ckpt,
            "corpus": args.corpus,
            "items": len(rows),
            "attempts": total,
            "classes": classes,
            "parses_rate": round((classes.get("elaboration", 0)
                                  + classes.get("compiles", 0)) / max(1, total), 3),
            "items_that_parse": items_any,
            "with_lean_words": with_words,
            "mean_chars": round(sum(chars) / max(1, len(chars)), 1),
            "candidates": args.candidates,
            "bytes": args.bytes}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ckpt", default=ckpt())
    ap.add_argument("--dev", default=None)
    ap.add_argument("--corpus", default="math", choices=["math", "book"])
    ap.add_argument("--items", default="")
    ap.add_argument("--candidates", type=int, default=3)
    ap.add_argument("--bytes", type=int, default=160)
    ap.add_argument("--topk", type=int, default=8)
    ap.add_argument("--temperature", type=float, default=0.9)
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--out", default=os.path.join(
        os.path.dirname(HERE), "research", "results", "leanwrite.json"))
    a = ap.parse_args()

    items = mathbook.LEAN_ITEMS if a.corpus == "book" else mathdata.ITEMS
    if a.items:
        want = set(a.items.split(","))
        items = [it for it in items if it["id"] in want]

    model, _ck = load_model(a.ckpt, dev=a.dev)
    dev = next(model.parameters()).device
    t0 = time.time()
    rows = run(model, items, a, dev)
    summary = summarize(rows, a)
    summary["seconds"] = round(time.time() - t0, 1)
    os.makedirs(os.path.dirname(a.out), exist_ok=True)
    with open(a.out, "w") as fh:
        json.dump({"summary": summary, "rows": rows}, fh, indent=2)
    print("LEANWRITE-DONE " + json.dumps(summary))
    return 0


if __name__ == "__main__":
    sys.exit(main())
