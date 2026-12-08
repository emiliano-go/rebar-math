"""Reading a spoken question as the Lean statement it is about.

A person asks "is n times 1 still n?"; every verb in this server takes a Lean
theorem. The gap between the two used to land on the caller, so a session
either formalised before it could be conversational or answered a question
nobody asked.

The reading is a rename over a fixed catalogue, not a guess, so it lives here
in the open and the reply quotes the statement it chose. A caller can then
disagree with an encoding it can read, instead of with a verdict it cannot
inspect. Three honesty rules hold the catalogue together:

    an unknown word is a refusal, never a silent drop: the residue is
    reported, because a dropped word is a different theorem;

    every reading says how sure it is, and an unsure reading names the word
    that makes it unsure;

    a calculus reading carries the proof the catalogue knows is standard, so
    verification is a compile and not a claim.

Nothing here talks to a model. The catalogue is text in and statements out,
which is what makes it testable.
"""

import re

#: A caller who already speaks Lean needs no reading at all.
VERBATIM = re.compile(r"^\s*(theorem|lemma|example)\b")

#: Question and request framing, removed before anything is read as a symbol.
#: Applied to a fixed point, because "prove that ..." carries two wrappers.
PREFIXES = [
    r"^(?:please|hey|so|okay|ok)\s+",
    r"^(?:can|could|would|will)\s+you\s+",
    r"^(?:tell|show)\s+me\s+",
    r"^(?:show|prove|check|verify|test)\s+",
    r"^(?:that|whether|if)\s+",
    r"^is\s+it\s+(?:true|the\s+case)\s+that\s+",
    r"^is\s+",
    r"^are\s+",
    r"^does\s+",
    r"^do\s+",
    r"^what\s+is\s+",
    r"^what's\s+",
    r"^whether\s+",
]

#: Spoken number words. Digits are read as themselves.
WORD_NUMBERS = {
    "zero": 0, "one": 1, "two": 2, "three": 3, "four": 4, "five": 5,
    "six": 6, "seven": 7, "eight": 8, "nine": 9, "ten": 10, "eleven": 11,
    "twelve": 12, "twenty": 20,
}

#: Operators as people say them. Longest phrase first, so "is less than or
#: equal to" is not eaten by "is less than", and every "is <relation>" form is
#: listed before the bare "is" that means plain equality.
OPERATORS = [
    (r"\bis\s+not\s+equal\s+to\b", "\u2260"),
    (r"\bis\s+not\b", "\u2260"),
    (r"\bdoes\s+not\s+equal\b", "\u2260"),
    (r"\bnot\s+equal\s+to\b", "\u2260"),
    (r"\bis\s+less\s+than\s+or\s+equal\s+to\b", "\u2264"),
    (r"\bis\s+greater\s+than\s+or\s+equal\s+to\b", "\u2265"),
    (r"\bis\s+at\s+most\b", "\u2264"),
    (r"\bis\s+at\s+least\b", "\u2265"),
    (r"\bis\s+less\s+than\b", "<"),
    (r"\bis\s+smaller\s+than\b", "<"),
    (r"\bis\s+greater\s+than\b", ">"),
    (r"\bis\s+bigger\s+than\b", ">"),
    (r"\bis\s+equal\s+to\b", "="),
    (r"\bis\s+the\s+same\s+as\b", "="),
    (r"\bless\s+than\s+or\s+equal\s+to\b", "\u2264"),
    (r"\bat\s+most\b", "\u2264"),
    (r"\bno\s+more\s+than\b", "\u2264"),
    (r"\bgreater\s+than\s+or\s+equal\s+to\b", "\u2265"),
    (r"\bat\s+least\b", "\u2265"),
    (r"\bno\s+less\s+than\b", "\u2265"),
    (r"\bless\s+than\b", "<"),
    (r"\bsmaller\s+than\b", "<"),
    (r"\bgreater\s+than\b", ">"),
    (r"\bbigger\s+than\b", ">"),
    (r"\bequals\b", "="),
    (r"\bequal\s+to\b", "="),
    (r"\bequal\b", "="),
    (r"\bthe\s+same\s+as\b", "="),
    (r"\bstill\b", "="),
    (r"\bgives\b", "="),
    (r"\bmakes\b", "="),
    (r"\bis\b", "="),
    (r"\bmultiplied\s+by\b", "*"),
    (r"\btimes\b", "*"),
    (r"\bplus\b", "+"),
    (r"\badded\s+to\b", "+"),
    (r"\bminus\b", "-"),
    (r"\bsubtract\w*\b", "-"),
    (r"\bsquared\b", "^ 2"),
    (r"\bcubed\b", "^ 3"),
    (r"\bto\s+the\s+power\s+of\b", "^"),
    (r"\bappended\s+to\b", "++"),
    (r"\bappend\w*\b", "++"),
    (r"\bempty\s+list\b", "[]"),
    (r"\band\b", "\u2227"),
    (r"\bbut\b", "\u2227"),
    (r"\bor\b", "\u2228"),
    (r"\bnot\b", "\u00ac"),
    (r"\bimplies\b", "\u2192"),
    (r"\bthen\b", "\u2192"),
]

#: Words that carry no symbol and change no theorem.
#: Words that carry no symbol and change no theorem. Article "a" is not
#: here: it is also the commonest variable name, and "a plus b" is a claim.
FILLER = ["the", "just", "really", "actually", "exactly", "that", "it",
          "truth", "true", "false", "now", "here", "value", "of", "for",
          "all", "every", "any"]

#: The copulas. They mean equality, but "is" also reads as identity, so a
#: claim that only a copula related is reported as a medium-confidence read.
COPULAS = r"\bstill\b|\bgives\b|\bmakes\b|\bis\b"

#: Words that state the relation outright, which removes the doubt a copula
#: leaves.
RELATION_WORDS = r"\bequals?\b|\bequal\s+to\b|\bless\s+than\b|\bgreater\s+than\b|\bsmaller\b|\bbigger\b|\bat\s+most\b|\bat\s+least\b|\bsame\s+as\b|\bnot\s+equal\b"

RELATIONS = "=\u2260<>\u2264\u2265"

LOGIC = "\u2227\u2228\u00ac\u2192"

#: Tokens a reading may keep. Anything else is a word the catalogue cannot
#: read, and an unread word is a different theorem, so it is refused.
SYMBOLS = set("*+-^=~<>\u2260\u2264\u2265\u2227\u2228\u00ac\u2192()") | {"[]", "++"}

#: How a type is shown to a person, LaTeX included.
TYPE_NAMES = {
    "Nat": "\\mathbb{N}",
    "Int": "\\mathbb{Z}",
    "Prop": "\\mathrm{Prop}",
    "List Nat": "\\mathrm{List}\\ \\mathbb{N}",
}

DERIVATIVE = re.compile(
    r"(?:the\s+)?(?:derivative|derivation|rate\s+of\s+change|d\s*/\s*dx)\s+"
    r"(?:of\s+)?x\s*(?:\^\s*(?P<caret>\d+)|(?P<power>\d+)|(?P<word>squared|cubed))?"
    r"\s*(?:,?\s*(?:at|when|evaluated\s+at)\s*(?P<at>-?\d+))",
    re.I)

LIMIT = re.compile(
    r"(?:the\s+)?limit\s+(?:of\s+)?x\s*"
    r"(?:\^\s*(?P<caret>\d+)|(?P<power>\d+)|(?P<word>squared|cubed))?"
    r"\s*(?:as\s+x\s+)?(?:tends\s+to|approaches|goes\s+to|\u2192|at)\s*(?P<at>-?\d+)",
    re.I)

# Words whose shapes this module does read, and the shape each one covers. A
# refusal that meets one of these says the word was understood and the shape
# was not, which is a different sentence from calling it unknown, and it points
# at the shape that would work.
FAMILY_WORDS = {
    "limit": "a power of $x$, as in `limit of x squared as x tends to 3`",
    "limits": "a power of $x$, as in `limit of x squared as x tends to 3`",
    "derivative": "a power of $x$, as in `the derivative of x squared at 3`",
    "derivatives": "a power of $x$, as in `the derivative of x squared at 3`",
    "d/dx": "a power of $x$, as in `d/dx of x squared at 3`",
    "rate": "a power of $x$, as in `the derivative of x squared at 3`",
    "sum": "the first $n$ odd numbers, as in `the sum of the first n odd "
           "numbers is n squared`",
    "sums": "the first $n$ odd numbers, as in `the sum of the first n odd "
            "numbers is n squared`",
    "series": "the first $n$ odd numbers, as in `the sum of the first n odd "
              "numbers is n squared`",
}


def reading(statement, latex, over, kind, confidence, note, prelude="",
            hints=(), why=""):
    """One encoding, with the confidence, the reason and the proof.

    ``note`` is a caveat about the reading; ``why`` says where a computed
    value comes from. They are different sentences, so they are different
    fields.
    """
    return {"statement": statement, "latex": latex, "over": over,
            "type": kind, "confidence": confidence, "note": note,
            "prelude": prelude, "hints": list(hints), "why": why}


def power_of(match):
    """The exponent a calculus phrase named, defaulting to the plain x."""
    if match.group("caret"):
        return int(match.group("caret"))
    if match.group("power"):
        return int(match.group("power"))
    word = (match.group("word") or "").lower()
    return {"squared": 2, "cubed": 3}.get(word, 1)


def derivative_reading(match):
    """d/dx of x^n at a, which is n * a^(n-1) and never a guess."""
    n = power_of(match)
    a = int(match.group("at"))
    value = 1 if n == 1 else n * a ** (n - 1)
    # Lean writes x^1 as x, so the n = 1 case is a different term.
    statement = ("theorem claim : HasDerivAt (fun x : \u211d => %s) "
                 "(%d : \u211d) (%d : \u211d)"
                 % ("x" if n == 1 else "x ^ %d" % n, value, a))
    if n == 1:
        hint = "by\n  simpa using hasDerivAt_id' (%d : \u211d)" % a
    else:
        hint = ("by\n"
                "  have h : HasDerivAt (fun x : \u211d => x ^ %d) "
                "((%d : \u211d) * (%d : \u211d) ^ (%d - 1)) (%d : \u211d) := by\n"
                "    simpa using hasDerivAt_pow %d (%d : \u211d)\n"
                "  norm_num at h\n"
                "  exact h" % (n, n, a, n, a, n, a))
    return reading(
        statement,
        "$\\frac{d}{dx}\\,x^{%d}\\big|_{x=%d} = %d$" % (n, a, value),
        "\\mathbb{R}", "R", "high",
        "", prelude="import Mathlib\n", hints=[hint],
        why="the power rule, so x^%d at %d gives %d * %d^%d"
            % (n, a, n, a, n - 1))


def limit_reading(match):
    """The limit of x^n as x tends to a, which is a^n for every n."""
    n = power_of(match)
    a = int(match.group("at"))
    value = a ** n
    statement = ("theorem claim : Filter.Tendsto (fun x : \u211d => x ^ %d) "
                 "(nhds (%d : \u211d)) (nhds (%d : \u211d))" % (n, a, value))
    hint = ("by\n"
            "  have h : Filter.Tendsto (fun x : \u211d => x ^ %d) "
            "(nhds (%d : \u211d)) (nhds ((%d : \u211d) ^ %d)) := by\n"
            "    simpa using (continuous_pow %d).tendsto (%d : \u211d)\n"
            "  norm_num at h\n"
            "  exact h" % (n, a, a, n, n, a))
    return reading(
        statement,
        "$\\lim_{x \\to %d} x^{%d} = %d$" % (a, n, value),
        "\\mathbb{R}", "R", "high",
        "", prelude="import Mathlib\n", hints=[hint],
        why="x^%d is continuous, so the limit is %d^%d" % (n, a, n))


def read_calculus(text):
    """The families that need Mathlib, read from the words a person used."""
    found = []
    match = DERIVATIVE.search(text)
    if match is not None:
        found.append(derivative_reading(match))
    match = LIMIT.search(text)
    if match is not None:
        found.append(limit_reading(match))
    return found


ODD_SUM = re.compile(
    r"(?:sum|total|adding\s+up|added\s+up)\s+(?:of\s+)?(?:the\s+)?"
    r"(?:first\s+)?n\s+(?:odd|uneven)\s+(?:numbers?|integers?|terms?)"
    r".{0,80}?(?:is|equals|gives|makes|=)\s*n\s*(?:\^\s*2|squared)",
    re.I | re.S)

#: Closed forms of a sum. These do not close by a tactic: the statement is about
#: every n at once, so the proof is induction with the recurrence, and the
#: catalogue carries it the way it carries the power rule.
SERIES = [
    (ODD_SUM,
     "theorem claim (n : Nat) : Finset.sum (Finset.range n) "
     "(fun k => 2 * k + 1) = n ^ 2",
     "by\n"
     "  induction n with\n"
     "  | zero => simp\n"
     "  | succ k ih => rw [Finset.sum_range_succ, ih]; ring",
     "$\\sum_{k<n} (2k+1) = n^{2}$",
     "each step adds the next odd number, and n^2 + (2n+1) = (n+1)^2, "
     "so the sum is a proof by induction and not a tactic search"),
]


def read_series(text):
    """Closed forms of a sum, which close by induction and not by a rung."""
    found = []
    for pattern, statement, proof, latex, why in SERIES:
        if pattern.search(text):
            found.append(reading(statement, latex, "\\mathbb{N}", "Nat",
                                 "high", "", prelude="import Mathlib\n",
                                 hints=[proof], why=why))
    return found


def normalize(text):
    """The sentence as symbols, and whether a copula was all that related it.

    The second value is the honesty flag: "n times 1 is n" could be read as
    identity or as equality, so the reading says which word it leaned on.
    """
    out = text.lower().strip()
    out = re.sub(r"[?!,;:'\"]+", " ", out)
    for _pass in range(4):
        before = out
        for prefix in PREFIXES:
            out = re.sub(prefix, " ", out, count=1)
        out = out.strip()
        if out == before:
            break
    spoken = bool(re.search(COPULAS, out)) and not re.search(RELATION_WORDS, out)
    for word, digits in WORD_NUMBERS.items():
        out = re.sub(r"\b%s\b" % word, str(digits), out, flags=re.I)
    for pattern, symbol in OPERATORS:
        out = re.sub(pattern, " %s " % symbol, out, flags=re.I)
    for word in FILLER:
        out = re.sub(r"\b%s\b" % word, " ", out, flags=re.I)
    out = re.sub(r"\s+", " ", out).strip()
    # "3 is < 5" leaves a copula stranded in front of the relation.
    out = re.sub(r"=\s*([<>\u2264\u2265\u2260])", r" \1 ", out)
    return out.strip("= ").strip(), spoken


def split_tokens(text):
    """Tokens and the words that could not be read, which are the refusal."""
    tokens, unknown = [], []
    for token in re.split(r"\s+", text):
        if token == "":
            continue
        if (token in SYMBOLS or re.fullmatch(r"-?\d+", token)
                or (len(token) == 1 and token.isalpha() and token.islower())):
            tokens.append(token)
        else:
            unknown.append(token)
    return tokens, unknown


def latex_of(expression):
    """The reading as the formula a person asked about."""
    out = expression.replace("++", "+\\!+")
    out = re.sub(r"\*\s*", "\\\\cdot ", out)
    out = re.sub(r"\s*\^\s*(-?\d+)", r"^{\1}", out)
    for symbol, tex in (("\u2227", "\\land"), ("\u2228", "\\lor"),
                        ("\u00ac", "\\lnot"), ("\u2192", "\\to"),
                        ("\u2260", "\\neq"), ("\u2264", "\\le"),
                        ("\u2265", "\\ge")):
        out = out.replace(symbol, " %s " % tex)
    return "$%s$" % re.sub(r"\s+", " ", out).strip()


def type_of(tokens):
    """The Lean type the claim belongs to, from the symbols it uses."""
    letters = [token for token in tokens if len(token) == 1 and token.isalpha()]
    if any(symbol in tokens for symbol in LOGIC):
        return "Prop", letters
    if "++" in tokens or "[]" in tokens:
        return "List Nat", letters
    if "-" in tokens or any(token.startswith("-") and token != "-"
                            for token in tokens):
        return "Int", letters
    return "Nat", letters


def read_symbolic(text):
    """A claim about whole numbers, integers, lists or propositions."""
    normalized, spoken = normalize(text)
    if normalized == "":
        return None, []
    tokens, unknown = split_tokens(normalized)
    if unknown:
        return None, unknown
    if not tokens:
        return None, []
    cut = next((index for index, token in enumerate(tokens)
                if token in RELATIONS or token == "\u2192"), None)
    if cut is None:
        return None, []
    kind, letters = type_of(tokens)
    display = " ".join(tokens)
    expression = display
    if not letters and kind in ("Nat", "Int"):
        # With no variable, the numerals need the type said out loud, which is
        # noise in the formula a person reads.
        expression = "(%s : %s) %s %s" % (" ".join(tokens[:cut]), kind,
                                          tokens[cut],
                                          " ".join(tokens[cut + 1:]))
    binder = ""
    if letters:
        binder = " (%s : %s)" % (" ".join(sorted(set(letters))), kind)
    statement = "theorem claim%s : %s" % (binder, expression)
    note = ""
    confidence = "high"
    if spoken:
        confidence = "medium"
        note = "a spoken copula related the two sides, which could mean identity"
    return reading(statement, latex_of(display), TYPE_NAMES.get(kind, kind),
                   kind, confidence, note), []


def read(text):
    """Every encoding the catalogue can justify, best first.

    The second value is the words it could not read. A calculus sentence is
    answered by the calculus family alone: the words around it are prose, not
    an equation to balance.
    """
    raw = (text or "").strip()
    if raw == "":
        return [], []
    if VERBATIM.match(raw):
        statement = raw.split(":=")[0].rstrip()
        return [reading(statement, "", "as written", "verbatim", "high",
                        "the question was already a Lean statement")], []
    found = read_calculus(raw)
    if found:
        return found, []
    found = read_series(raw)
    if found:
        return found, []
    symbolic, unknown = read_symbolic(raw)
    readings = [symbolic] if symbolic is not None else []
    return readings, unknown
