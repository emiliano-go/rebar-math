"""The math model as an MCP server, over stdio.

A harness acts on tools, so this process gives a session the math model's
verbs instead of asking a person to remember CLI flags:

    math_ask       read a question as the statement it is about, then check it
    math_status    what is installed, and where
    math_check     compile Lean source and return the diagnostics
    math_ladder    try the generic tactic ladder, which is search and no model
    math_prove     generate a proof, let Lean judge it, feed the errors back

The truth this server is built to keep visible: the ladder solves the
statements it was measured on, and the byte model does not solve anything the
ladder misses. Both are offered, labelled, so a result is read for what it is.

A question arrives in words, and a formal statement does not. ``phrase`` reads
the words against a fixed catalogue and the reply quotes the statement it
chose, so a caller can argue with an encoding it can see. The catalogue refuses
what it cannot read: an unknown word is named rather than dropped, because a
dropped word is a different theorem.

A reply is a short Markdown summary, because the reader is a model that is
talking to a person: the text says what happened, on which rung or in which
round, with the LaTeX and the Lean it produced. The same fields travel in
``structuredContent`` for a client that wants them as data, and nothing here
writes the sentences a model should say. It states the outcome and the model
phrases it.

Transport is newline-delimited JSON-RPC on stdin and stdout, the stdio
transport MCP clients speak. One JSON object per line and nothing else on
stdout: a stray print corrupts the stream, so human text goes to stderr.
"""

import json
import os
import re
import sys
import time
import traceback

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "corpus"))
sys.path.insert(0, os.path.join(ROOT, "model"))

import rebar_paths  # noqa: E402

SERVER_INFO = {"name": "rebar-math", "version": "0.1.0"}
PROTOCOL_VERSION = "2025-06-18"
_MODEL = None


def log(message):
    """Human text, on stderr, so the JSON-RPC stream stays clean."""
    sys.stderr.write("rebar-math: %s\n" % message)
    sys.stderr.flush()


def tool_specs():
    """The tool list, with schemas a client renders as arguments."""
    return [
        {
            "name": "math_ask",
            "description": (
                "Answer a question phrased the way a person asked it. Pass "
                "their words: this reads the sentence against a fixed "
                "catalogue of encodings, quotes the Lean statement it chose, "
                "then checks that statement. Use it for an informal request; "
                "use math_ladder when you already have a Lean statement."),
            "inputSchema": {
                "type": "object",
                "properties": {
                    "question": {
                        "type": "string",
                        "description": (
                            "The words the person used, as close to verbatim "
                            "as you can keep them."),
                    },
                    "project": {"type": "string", "default": "auto"},
                    "timeout": {"type": "number", "default": 120},
                },
                "required": ["question"],
            },
        },
        {
            "name": "math_status",
            "description": (
                "Report whether the model, Lean, Mathlib and the corpora are "
                "installed, with the path of each and what to run when "
                "something is missing."),
            "inputSchema": {"type": "object", "properties": {}},
        },
        {
            "name": "math_check",
            "description": (
                "Compile Lean source and return Lean's verdict and "
                "diagnostics. Use it to test a statement or a proof you "
                "already have. Placeholders (sorry, admit) never pass."),
            "inputSchema": {
                "type": "object",
                "properties": {
                    "source": {"type": "string",
                               "description": "The Lean source to compile."},
                    "project": {
                        "type": "string",
                        "description": (
                            "auto (default) for the local Mathlib if there is "
                            "one, core for core Lean only, or a project path."),
                        "default": "auto"},
                },
                "required": ["source"],
            },
        },
        {
            "name": "math_ladder",
            "description": (
                "Try the ordered tactic ladder (rfl, decide, simp, omega, "
                "grind) against a statement. This is search, not the model, "
                "and it is the stronger of the two: it closes the statements "
                "it was measured on."),
            "inputSchema": {
                "type": "object",
                "properties": {
                    "statement": {
                        "type": "string",
                        "description": (
                            "A Lean theorem statement, without a proof: "
                            "theorem t (n : Nat) : n + 0 = n"),
                    },
                    "prelude": {
                        "type": "string",
                        "description": (
                            "Lines before the theorem, for example an "
                            "import or a definition."),
                        "default": ""},
                    "project": {"type": "string", "default": "auto"},
                    "timeout": {"type": "number", "default": 120},
                },
                "required": ["statement"],
            },
        },
        {
            "name": "math_prove",
            "description": (
                "Run the model's repair loop: generate a proof, have Lean "
                "judge it, feed the diagnostics into the next round. Reports "
                "each round so a failure is visible rather than asserted. On "
                "the measured corpora this solves nothing the ladder misses."),
            "inputSchema": {
                "type": "object",
                "properties": {
                    "statement": {
                        "type": "string",
                        "description": (
                            "A Lean theorem statement, without a proof.")},
                    "prelude": {"type": "string", "default": ""},
                    "rounds": {"type": "number", "default": 2},
                    "candidates": {"type": "number", "default": 2},
                    "bytes": {"type": "number", "default": 120},
                    "project": {"type": "string", "default": "auto"},
                },
                "required": ["statement"],
            },
        },
    ]


def resolve_project(value):
    """``auto`` means the local Mathlib when there is one, ``core`` means none."""
    import leancheck
    if value in (None, "", "auto"):
        return leancheck.default_project()
    if value in ("core", "none"):
        return None
    return os.path.abspath(os.path.expanduser(value))


def statement_only(text):
    """Drop a proof the caller pasted after ``:=``: the model writes that part."""
    head, sep, _tail = text.partition(":=")
    return (head if sep else text).rstrip()


def item_for(statement, prelude=""):
    """The corpus item shape the prompt builders and the gate expect."""
    return {"id": "adhoc", "topic": "adhoc", "statement": statement_only(statement),
            "prelude": prelude or "", "gold": "", "latex": "", "kind": "adhoc"}


def load_model():
    """The checkpoint, loaded once per server process."""
    global _MODEL
    if _MODEL is None:
        import core
        log("loading %s" % rebar_paths.ckpt())
        _MODEL, _ck = core.load_model(rebar_paths.ckpt(), dev="cpu")
    return _MODEL


def do_status(_args):
    return rebar_paths.report()


def do_check(args):
    import leancheck
    project = resolve_project(args.get("project", "auto"))
    started = time.time()
    result = leancheck.compile_lean(args["source"], project=project,
                                    timeout=float(args.get("timeout", 300)))
    return {"ok": result["ok"], "errors": result["errors"][:8],
            "warnings": result.get("warnings", [])[:4],
            "project": project or "core Lean",
            "seconds": round(time.time() - started, 2)}


def do_ladder(args):
    import mathdata
    import tactics
    item = item_for(args["statement"], args.get("prelude", ""))
    project = resolve_project(args.get("project", "auto"))
    outcome = tactics.solve(item, project, float(args.get("timeout", 120)))
    outcome["statement"] = item["statement"]
    outcome["project"] = project or "core Lean"
    winner = (outcome.get("rungs") or [None])[-1]
    if outcome.get("solved") and winner is not None:
        # The proof as Lean would read it, so a reply can show the theorem.
        outcome["source"] = mathdata.candidate_source(item, "by " + winner["tactic"])
    return outcome


def do_prove(args):
    import leancheck
    import mathdata
    import mathrepair
    item = item_for(args["statement"], args.get("prelude", ""))
    project = resolve_project(args.get("project", "auto"))
    rounds = max(1, int(args.get("rounds", 2)))
    candidates = max(1, int(args.get("candidates", 2)))
    nbytes = max(16, int(args.get("bytes", 120)))
    head = {"statement": item["statement"], "rounds": rounds,
            "candidates": candidates}
    model = load_model()
    attempt, errors, log_rows = None, None, []
    for round_index in range(1, rounds + 1):
        if attempt is None:
            prompt = mathdata.prompt_for(item)
        else:
            prompt = mathrepair.build_prompt(item, attempt, errors)
        best = None
        for candidate in range(candidates):
            topk = 0 if (round_index == 1 and candidate == 0) else 40
            seed = 1000 * round_index + candidate
            text, hits = mathrepair.sample(model, prompt, nbytes, "cpu", topk,
                                           0.9, seed)
            source = mathdata.candidate_source(item, text)
            result = leancheck.compile_lean(source, project=project,
                                            timeout=180)
            log_rows.append({"round": round_index, "candidate": candidate,
                             "topk": topk, "copy_hits": hits,
                             "generated": text[:200],
                             "ok": result["ok"],
                             "errors": result["errors"][:3]})
            if result["ok"]:
                return dict(head, solved=True, round=round_index,
                            proof=text[:400], source=source,
                            attempts=log_rows, project=project or "core Lean")
            if best is None:
                best = (text, result["errors"])
        attempt, errors = best
    return dict(head, solved=False, round=None, proof=None,
                last_attempt=attempt[:200] if attempt else "",
                last_errors=(errors or [])[:4], attempts=log_rows,
                project=project or "core Lean")


def do_ask(args):
    """Read the question, then check the statement the catalogue chose.

    A reading that carries a proof is compiled first: a carried proof is a
    known result, so it is cheaper and more certain than searching for one.
    The ladder runs only when nothing was carried, which is the arithmetic
    case it exists for.
    """
    import leancheck
    import mathdata
    import phrase
    import tactics
    question = args["question"]
    readings, unknown = phrase.read(question)
    payload = {"question": question, "readings": readings, "unknown": unknown,
               "solved": None, "via": None}
    if not readings:
        return payload
    chosen = readings[0]
    project = resolve_project(args.get("project", "auto"))
    item = item_for(chosen["statement"], chosen.get("prelude", ""))
    timeout = float(args.get("timeout", 120))
    payload.update({"chosen": chosen, "project": project or "core Lean"})
    for hint in chosen.get("hints") or []:
        source = mathdata.candidate_source(item, hint)
        checked = leancheck.compile_lean(source, project=project, timeout=timeout)
        if checked["ok"]:
            payload.update({"solved": True, "via": "catalogue",
                            "rung": "the catalogue's proof", "source": source,
                            "seconds": checked["seconds"]})
            return payload
    outcome = tactics.solve(item, project, timeout)
    payload.update({"rung": outcome.get("rung"), "tried": outcome.get("tried"),
                    "rungs": outcome.get("rungs") or [],
                    "seconds": outcome.get("seconds"),
                    "solved": bool(outcome.get("solved"))})
    winner = (payload["rungs"] or [None])[-1]
    if payload["solved"] and winner is not None:
        payload["source"] = mathdata.candidate_source(item,
                                                      "by " + winner["tactic"])
        payload["via"] = "ladder"
    return payload


# --- replies ---------------------------------------------------------------
#
# The text block is what a session shows and what a model reasons about, so it
# is a summary in sentences: the outcome, the rung or round that produced it,
# and what came back when it failed. The fields stay in structuredContent, and
# nothing below phrases a sentence for the model to repeat.

_TEMP_PREFIX = re.compile(r"^[^\s:]*\.lean:\d+:\d+:\s*")
_VERSION = re.compile(r"version (\d+\.\d+\.\d+)")


def tidy(one):
    """One diagnostic, without the temp file name Lean always prefixes."""
    return _TEMP_PREFIX.sub("", str(one)).strip()


def fence(lang, body):
    """A fenced block, with the empty case made explicit."""
    return "```%s\n%s\n```" % (lang, (body or "").rstrip() or "(empty)")


def tidy_all(rows, keep=6):
    """Diagnostics as lines, capped, so a reply stays readable."""
    out = [tidy(one) for one in rows or []]
    if not out:
        return ["(no message)"]
    if len(out) > keep:
        return out[:keep] + ["... %d more" % (len(out) - keep)]
    return out


def version_number(text):
    """The bare version out of `lean --version`, which is one long line."""
    found = _VERSION.search(text or "")
    return found.group(1) if found else ""


def project_label(project):
    """How somebody would name the project the oracle ran against."""
    if not project:
        return "core Lean"
    import rebar_paths
    mathlib = rebar_paths.mathlib_project()
    if mathlib and os.path.abspath(str(project)) == os.path.abspath(mathlib):
        return "Mathlib"
    return os.path.basename(str(project).rstrip(os.sep)) or str(project)


def plural(count, word):
    """`1 round`, `2 rounds`."""
    return "%d %s" % (count, word if count == 1 else word + "s")


def text_status(payload):
    """What is installed, in the order somebody hits it."""
    ready = bool(payload.get("ready"))
    ckpt = payload.get("default_checkpoint") or "(unknown)"
    lean = payload.get("lean")
    mathlib = payload.get("mathlib")
    version = version_number(payload.get("lean_version"))
    return "\n".join([
        "- Model: %s" % ("ready at `%s`" % ckpt if ready
                         else "missing, expected `%s`" % ckpt),
        "- Lean: %s" % ("`%s` %s" % (lean, version) if lean
                        else "not installed, `--lean` adds it"),
        "- Mathlib: %s" % ("`%s`%s" % (mathlib,
                                        "" if payload.get("mathlib_built")
                                        else ", not built")
                            if mathlib else "absent, so only core Lean is available"),
    ])


def text_check(payload):
    """Lean's verdict, and the messages when it rejected the source."""
    project = project_label(payload.get("project"))
    if payload.get("ok"):
        out = "Compiles against %s in %s s." % (project, payload.get("seconds"))
        if payload.get("warnings"):
            out += "\n\nWarnings:\n\n" + fence("text",
                                               "\n".join(tidy_all(payload["warnings"], 4)))
        return out
    return "Lean rejects it against %s:\n\n%s" % (
        project, fence("text", "\n".join(tidy_all(payload.get("errors")))))


def text_ladder(payload):
    """The rung that closed it, or every rung that did not."""
    statement = payload.get("statement") or payload.get("id") or ""
    project = project_label(payload.get("project"))
    rungs = payload.get("rungs") or []
    tried = payload.get("tried") or len(rungs)
    if payload.get("solved"):
        return ("Solved by `%s` on try %d of %s in %s s, against %s.\n\n%s"
                % (payload.get("rung"), tried, plural(len(rungs), "rung"),
                   payload.get("seconds"), project,
                   fence("lean", payload.get("source"))))
    names = ", ".join("`%s`" % r.get("name") for r in rungs) or "(none)"
    last = (rungs[-1].get("errors") if rungs else None) or []
    return ("None of the %s closed `%s` against %s in %s s: %s.\n\n"
            "The last rung failed with:\n\n%s"
            % (plural(tried, "rung"), statement, project,
               payload.get("seconds"), names,
               fence("text", "\n".join(tidy_all(last, 4)))))


def text_prove(payload):
    """What the loop tried, and what it ended on."""
    rounds = payload.get("rounds") or 0
    candidates = payload.get("candidates") or 0
    attempts = payload.get("attempts") or []
    if payload.get("solved"):
        where = "Solved in round %d" % (payload.get("round") or 0)
        if rounds > 1:
            where += " of %s" % plural(rounds, "round")
        tried = "" if candidates <= 1 else ", with %s" % plural(candidates, "candidate")
        return "%s%s.\n\n%s" % (where, tried, fence("lean", payload.get("source")))
    lines = ["Not solved after %s of %s."
             % (plural(rounds, "round"), plural(candidates, "candidate"))]
    if attempts:
        lines += ["", "| round | candidates | compiled | bytes copied |",
                  "| --- | --- | --- | --- |"]
        for round_index in sorted({row.get("round") for row in attempts}):
            rows = [r for r in attempts if r.get("round") == round_index]
            lines.append("| %s | %d | %d | %d |"
                         % (round_index, len(rows),
                            sum(1 for r in rows if r.get("ok")),
                            sum(r.get("copy_hits") or 0 for r in rows)))
        blank = sum(1 for row in attempts
                    if not (row.get("generated") or "").strip())
        if blank:
            lines += ["", "Whitespace only, and so rejected: %d of %d candidates."
                      % (blank, len(attempts))]
    if (payload.get("last_attempt") or "").strip():
        lines += ["", "The last thing it wrote:", "",
                  fence("text", payload["last_attempt"])]
    if payload.get("last_errors"):
        lines += ["", "Lean on that attempt:", "",
                  fence("text", "\n".join(tidy_all(payload["last_errors"], 3)))]
    return "\n".join(lines)


def text_ask(payload):
    """The reading that was chosen, and what Lean made of it."""
    question = payload.get("question") or ""
    readings = payload.get("readings") or []
    if not readings:
        return text_unread(payload)
    chosen = readings[0]
    lines = ["You asked: %s" % question, ""]
    if chosen.get("type") == "verbatim":
        lines.append("That is already a Lean statement:")
    elif chosen.get("latex"):
        lines.append("I read that as %s over $%s$:"
                     % (chosen["latex"], chosen.get("over") or ""))
    else:
        lines.append("I read that as:")
    lines.append("")
    lines.append(fence("lean", (chosen.get("prelude") or "")
                       + chosen["statement"]))
    if payload.get("via") == "ladder":
        lines.append("")
        lines.append("Closed by `%s` on try %d of %d, in %s s, against %s."
                     % (payload.get("rung"), payload.get("tried") or 0,
                        len(payload.get("rungs") or []),
                        payload.get("seconds"),
                        project_label(payload.get("project"))))
    elif payload.get("via") == "catalogue":
        took = "%.1f" % float(payload.get("seconds") or 0)
        lines.append("")
        if payload.get("rungs"):
            lines.append("The ladder did not close it; the catalogue's proof "
                         "does, against %s in %s s."
                         % (project_label(payload.get("project")), took))
        else:
            lines.append("The catalogue's proof closes it against %s in %s s."
                         % (project_label(payload.get("project")), took))
    else:
        lines.append("")
        lines.append("Lean did not close it: the ladder tried %d rungs and the "
                     "catalogue has no proof for this reading."
                     % len(payload.get("rungs") or []))
    if payload.get("source"):
        lines.append("")
        lines.append(fence("lean", payload["source"]))
    if chosen.get("why"):
        lines.append("")
        lines.append("Where the value comes from: %s." % chosen["why"])
    if chosen.get("note"):
        lines.append("")
        lines.append("One caveat: %s." % chosen["note"])
    others = readings[1:]
    if others:
        lines.append("")
        lines.append("Another reading of the same sentence:")
        for other in others:
            lines.append("")
            lines.append(fence("lean", (other.get("prelude") or "")
                               + other["statement"]))
    return "\n".join(lines)


def text_unread(payload):
    """The refusal, with the word that caused it, so the next turn can fix it."""
    import phrase
    question = payload.get("question") or ""
    unknown = payload.get("unknown") or []
    families = [word for word in unknown if word in phrase.FAMILY_WORDS]
    others = [word for word in unknown if word not in phrase.FAMILY_WORDS]
    if others or families:
        parts = []
        if others:
            named = ", ".join("`%s`" % word for word in others)
            verb = "is not a symbol" if len(others) == 1 else "are not symbols"
            parts.append("%s %s this catalogue knows" % (named, verb))
        if families:
            shapes = []
            for word in families:
                shape = phrase.FAMILY_WORDS[word]
                if shape not in shapes:
                    shapes.append(shape)
            named = ", ".join("`%s`" % word for word in families)
            verb = "is a word I read" if len(families) == 1 else "are words I read"
            parts.append("%s %s, but not in this shape: what I do turn into "
                         "Lean is %s" % (named, verb, " and ".join(shapes)))
        return ("I cannot read %s as a statement: %s.\n\nA statement names its "
                "objects and their relation, for example "
                "`theorem claim (n : Nat) : n + 0 = n`."
                % (json.dumps(question), "; ".join(parts)))
    return ("I cannot find a claim in %s: nothing there relates two sides.\n\n"
            "Say the relation, for example `n times 1 is n` or "
            "`theorem claim (n : Nat) : n + 0 = n`." % json.dumps(question))


RENDERERS = {"math_status": text_status, "math_check": text_check,
             "math_ask": text_ask,
             "math_ladder": text_ladder, "math_prove": text_prove}


HANDLERS = {"math_status": do_status, "math_check": do_check,
            "math_ask": do_ask,
            "math_ladder": do_ladder, "math_prove": do_prove}


def send(payload):
    sys.stdout.write(json.dumps(payload, default=str) + "\n")
    sys.stdout.flush()


def reply(request_id, result):
    send({"jsonrpc": "2.0", "id": request_id, "result": result})


def fail(request_id, code, message):
    send({"jsonrpc": "2.0", "id": request_id,
          "error": {"code": code, "message": message}})


def handle(request):
    """One JSON-RPC message in, at most one response out."""
    method = request.get("method")
    request_id = request.get("id")
    params = request.get("params") or {}
    if method == "initialize":
        requested = params.get("protocolVersion") or PROTOCOL_VERSION
        reply(request_id, {"protocolVersion": requested,
                           "capabilities": {"tools": {"listChanged": False}},
                           "serverInfo": SERVER_INFO})
    elif method in ("notifications/initialized", "initialized",
                    "notifications/cancelled"):
        return  # notifications carry no id and take no answer
    elif method == "ping":
        reply(request_id, {})
    elif method == "tools/list":
        reply(request_id, {"tools": tool_specs()})
    elif method == "tools/call":
        name = params.get("name")
        handler = HANDLERS.get(name)
        if handler is None:
            fail(request_id, -32602, "unknown tool %r" % name)
            return
        try:
            payload = handler(params.get("arguments") or {})
        except KeyError as exc:
            fail(request_id, -32602, "missing argument %s" % exc)
            return
        except Exception as exc:  # a tool error is content, not a dead session
            log("%s failed: %s" % (name, traceback.format_exc().strip()))
            reply(request_id, {"content": [{"type": "text",
                                            "text": "%s failed: %s: %s" % (
                                                name, type(exc).__name__, exc)}],
                               "isError": True})
            return
        render = RENDERERS.get(name)
        text = (render(payload) if render is not None
                else json.dumps(payload, indent=2, default=str))
        reply(request_id, {"content": [{"type": "text", "text": text}],
                           "structuredContent": payload})
    else:
        if request_id is not None:
            fail(request_id, -32601, "unsupported method %r" % method)


def main():
    log("ready, %d tools, model %s" % (len(tool_specs()),
                                       "present" if os.path.exists(
                                           rebar_paths.ckpt()) else "missing"))
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        try:
            request = json.loads(line)
        except ValueError as exc:
            log("undecodable line: %s" % exc)
            continue
        if isinstance(request, list):  # batch
            for one in request:
                handle(one)
            continue
        handle(request)
    return 0


if __name__ == "__main__":
    sys.exit(main())
