"""Premise retrieval: the half of option B that survives.

The suffix table in ``openbook`` can only copy a page that already exists
verbatim, and a 3.3 MB Mathlib book covers 0/28 of our statements at
16-byte keys. What the literature does instead is premise selection: given
the goal, fetch the *names* of the lemmas whose statements resemble it.
The name is a token, so it can be substituted into a rung template - which
is the codegen discipline (template plus rename) aimed at proofs instead
of source files.

Index: every ``theorem``/``lemma`` declaration in Mathlib's source, with
its signature text up to the first ``:=``. Query: the goal statement.
Score: idf-weighted overlap of identifier tokens, normalised by the
declaration's size so a one-line lemma is not buried by a long one.

Nothing here parses Lean. The signature window is a heuristic; it is
measured by recall@k against known lemma names, not trusted.

Usage:
    python premise.py --build [--root PATH]
    python premise.py --query "HasDerivAt (fun x : ℝ => x^2) 6 3" [--top 10]
"""

import argparse
import json
import math
import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                os.pardir, "model"))
from rebar_paths import mathlib_project  # noqa: E402

CACHE = os.environ.get("REBAR_PREMISE", "/tmp/rebar_premise.json")
SCOPE_RE = re.compile(
    r"^[ \t]*(?:namespace[ \t]+([\w.]+)"
    r"|end[ \t]+([\w.]+)"
    # Attributes and modifiers sit on the same line as the declaration:
    # ``@[simp, grind =] theorem length_append ...``. Matching only a bare
    # ``theorem``/``lemma`` at line start left every attributed lemma out of
    # the index - 11 of 47 bench pairs had a gold name that was never there,
    # and the shortfall read as a retrieval failure. Attributes on their own
    # line above the declaration are still missed; that is a known gap.
    r"|(?:@\[[^\]\n]*\][ \t]*)*"
    r"(?:(?:protected|private|noncomputable|scoped|partial)[ \t]+)*"
    r"(?:theorem|lemma)[ \t]+([^\s:{(]+))", re.M)
COMMENT_RE = re.compile(r"/-.*?-|--[^\n]*", re.S)
# An equation-compiler body carries no ``:=``: its match arms follow the
# conclusion on their own indented lines. Stopping only at ``:=`` swallowed
# them, so ``pow_le_pow_left₀`` was indexed with its ``by simp`` arms in the
# signature and ranked past 5000 for the goal it proves (measured).
ARM_RE = re.compile(r"\n[ \t]*\|")

# Identifiers alone are not enough: "0 <= x ^ 2" has one identifier and
# four symbols, and the lemma that proves it is recognised by the shape.
# Numbers and operator runs are tokens too, and the unicode type sigils are
# normalised so a query typed as "Real" meets a signature spelled "ℝ".
TOK_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*|<=|>=|≠|≤|≥|∧|∨|¬|→|\^|\*|\||=|/|\d+")
NORM = {"ℝ": " Real ", "ℕ": " Nat ", "ℤ": " Int ", "ℚ": " Rat ",
        "𝕜": " k ", "𝔸": " A ", "√": " sqrt "}

# Tokens that carry no premise signal: Lean keywords and the punctuation
# words. Single-letter binders are NOT in this list - whether they help is a
# measured question (see KEEP_SINGLE).
STOP = set("""theorem lemma def fun forall with where have let show from by at
haveEq Prop Type Sort sorry exact apply intro rw simp noncomputable
instance structure class""".split())

# Measured: keeping single-letter binders raises recall@10 from 1/8 to 3/8 on
# the eval set below. The intuition said the opposite - a lemma spells its
# binders differently from the goal - but two statements about the same topic
# often share nothing else.
KEEP_SINGLE = True


def strip_comments(text):
    return COMMENT_RE.sub(" ", text)


def decls_in(text):
    """(qualified name, signature) for each theorem or lemma.

    The namespace stack is tracked because ``sqrt_sq_eq_abs`` is only
    usable as ``Real.sqrt_sq_eq_abs``: a rung that substitutes a bare name
    fails at elaboration, which would look like a retrieval failure.
    Sections are not tracked - they scope variables, not names - and a bare
    ``end`` never pops a namespace.
    """
    text = strip_comments(text)
    stack = []
    out = []
    for m in SCOPE_RE.finditer(text):
        ns, end_ns, name = m.group(1), m.group(2), m.group(3)
        if ns:
            stack.extend(part for part in ns.split(".") if part)
            continue
        if end_ns:
            parts = [part for part in end_ns.split(".") if part]
            for part in reversed(parts):
                if stack and stack[-1] == part:
                    stack.pop()
            continue
        rest = text[m.end():m.end() + 800]
        cut = len(rest)
        for stop in (" :=", " where", "\n\ntheorem", "\n\nlemma"):
            i = rest.find(stop)
            if i >= 0:
                cut = min(cut, i)
        arm = ARM_RE.search(rest)
        if arm:
            cut = min(cut, arm.start())
        sig = re.sub(r"\s+", " ", rest[:cut]).strip()
        full = ".".join(stack + [name]) if stack else name
        # Precompute the token set: retrieve() otherwise re-tokenises every
        # one of ~180k signatures for every query.
        out.append([full, sig, " ".join(sorted(tokens(sig)))])
    return out


def tokens(s):
    for sigil, word in NORM.items():
        s = s.replace(sigil, word)
    # Numerals are dropped: a rare literal like 6 gives a lemma the highest
    # idf in the index and buries the family lemma that actually applies.
    keep = []
    for t in TOK_RE.findall(s):
        if t in STOP or t.isdigit():
            continue
        if t.isalpha() and len(t) == 1 and not KEEP_SINGLE:
            continue
        keep.append(t)
    return set(keep)


def build(roots, max_files=1500, max_decls=40000):
    """Index every root's declarations into one table.

    Mathlib alone is not the library a proof sees: ``List.length_append``,
    ``List.map_append`` and most of the list algebra live in core, under the
    toolchain's ``src/lean``. An index over Mathlib only reported 11 of 47
    bench pairs as unretrievable when the truth was that their lemmas were
    never indexed - a coverage hole that reads as a retrieval failure.
    """
    if isinstance(roots, str):
        roots = [roots]
    decls = []
    files = []
    for root in roots:
        for dirpath, _dirnames, names in os.walk(root):
            for nm in sorted(names):
                if nm.endswith(".lean"):
                    files.append(os.path.join(dirpath, nm))
    files.sort()
    if len(files) > max_files:
        # Stride, never slice: the first 900 files alphabetically are all
        # Mathlib/Algebra, and the derivative lemmas live in Analysis.
        stride = len(files) / float(max_files)
        files = [files[int(i * stride)] for i in range(max_files)]
    for path in files[:max_files]:
        try:
            with open(path, encoding="utf-8", errors="replace") as fh:
                src = fh.read()
        except OSError:
            continue
        for row in decls_in(src):
            decls.append(row)
            if len(decls) >= max_decls:
                break
        if len(decls) >= max_decls:
            break
    df = {}
    for row in decls:
        for t in row[2].split():
            df[t] = df.get(t, 0) + 1
    data = {"decls": decls, "df": df, "n": len(decls), "files": len(files[:max_files])}
    with open(CACHE, "w", encoding="utf-8") as fh:
        json.dump(data, fh)
    return data


def load():
    if not os.path.exists(CACHE):
        return None
    with open(CACHE, encoding="utf-8") as fh:
        return json.load(fh)


def score(query_toks, sig_toks, df, n, mode="cosine"):
    """Similarity of a goal to a declaration's signature.

    ``cosine``: idf-weighted overlap divided by both sizes - favours
    declarations about exactly this topic.
    ``coverage``: divided by the query's own idf mass only - favours any
    declaration that *covers* the goal's vocabulary, however long it is.

    Which one is better is measured (recall@k against known lemma names),
    not argued.
    """
    inter = query_toks & sig_toks
    if not inter:
        return 0.0
    s = sum(math.log((n + 1.0) / (df.get(t, 0) + 1.0)) for t in inter)
    if mode == "coverage":
        base = sum(math.log((n + 1.0) / (df.get(t, 0) + 1.0)) for t in query_toks)
        return s / base if base > 0 else 0.0
    return s / math.sqrt(len(query_toks) * max(len(sig_toks), 1))


def retrieve(data, statement, top=5, mode="cosine"):
    """Top-k declaration names for a goal statement."""
    q = tokens(statement)
    scored = []
    for row in data["decls"]:
        name = row[0]
        st = row[2].split() if len(row) > 2 else tokens(row[1])
        s = score(q, set(st), data["df"], data["n"], mode=mode)
        if s > 0:
            scored.append((s, name))
    scored.sort(key=lambda kv: -kv[0])
    seen = set()
    out = []
    for s, name in scored:
        if name in seen:
            continue
        seen.add(name)
        out.append({"name": name, "score": round(s, 3)})
        if len(out) >= top:
            break
    return out


EVAL = [
    ("(x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) 6 3", "hasDerivAt_pow"),
    ("(x : ℝ) : HasDerivAt (fun y : ℝ => Real.sin y) (Real.cos x) x",
     "Real.hasDerivAt_sin"),
    ("(x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp y) (Real.exp x) x",
     "Real.hasDerivAt_exp"),
    ("(x : ℝ) : Real.sqrt (x ^ 2) = |x|", "Real.sqrt_sq_eq_abs"),
    ("Nat.Prime 2", "Nat.prime_two"),
    ("(x : ℝ) : 0 ≤ x ^ 2", "sq_nonneg"),
    ("(k : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * k) k", "hasDerivAt_pow"),
    ("(x : ℝ) : HasDerivAt (fun y : ℝ => y) 1 x", "hasDerivAt_id"),
]


def eval_recall(data, mode="cosine", ks=(1, 3, 5, 10)):
    """Recall@k of the gold lemma, and what was returned when it missed."""
    hits = {k: 0 for k in ks}
    misses = []
    for statement, gold in EVAL:
        rows = retrieve(data, statement, top=max(ks), mode=mode)
        names = [r["name"] for r in rows]
        for k in ks:
            if gold in names[:k]:
                hits[k] += 1
        if gold not in names[:ks[0]]:
            misses.append((statement, gold, names[:5]))
    return {"mode": mode, "n": len(EVAL),
            "hit": hits, "misses": misses}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--build", action="store_true")
    ap.add_argument("--eval", action="store_true")
    ap.add_argument("--root", action="append", default=None,
                    help="repeatable; defaults to the Mathlib checkout")
    ap.add_argument("--core-root",
                    default=os.path.expanduser(
                        "~/.elan/toolchains/leanprover--lean4---v4.37.0-rc2"
                        "/src/lean"))
    ap.add_argument("--max-files", type=int, default=9000)
    ap.add_argument("--max-decls", type=int, default=200000)
    ap.add_argument("--query", default="")
    ap.add_argument("--top", type=int, default=10)
    ap.add_argument("--mode", default="cosine")
    args = ap.parse_args()

    if args.build:
        roots = args.root or ([os.path.join(mathlib_project(), "Mathlib")]
                          if mathlib_project() else [])
        if args.core_root and os.path.isdir(args.core_root):
            roots.append(args.core_root)
        data = build(roots, max_files=args.max_files,
                     max_decls=args.max_decls)
        print("PREMISE-INDEX decls=%d files=%d cache=%s"
              % (data["n"], data["files"], CACHE), flush=True)
        return 0
    data = load()
    if data is None:
        print("no index; run --build", file=sys.stderr)
        return 2
    if args.eval:
        for mode in ("cosine", "coverage"):
            r = eval_recall(data, mode=mode)
            print("%-9s recall@1=%d@3=%d@5=%d@10=%d of %d"
                  % (mode, r["hit"][1], r["hit"][3], r["hit"][5],
                     r["hit"][10], r["n"]), flush=True)
            for statement, gold, got in r["misses"]:
                print("   MISS %-28s want %s got %s"
                      % (statement[:28], gold, ", ".join(got[:3])), flush=True)
        return 0
    if not args.query:
        print("nothing to query", file=sys.stderr)
        return 2
    for row in retrieve(data, args.query, top=args.top, mode=args.mode):
        print("%-8.3f %s" % (row["score"], row["name"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
