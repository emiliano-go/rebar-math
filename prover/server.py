"""The math model as an MCP server, over stdio.

A harness acts on tools, so this process gives a session the math model's
verbs instead of asking a person to remember CLI flags:

    math_status    what is installed, and where
    math_check     compile Lean source and return the diagnostics
    math_ladder    try the generic tactic ladder, which is search and no model
    math_prove     generate a proof, let Lean judge it, feed the errors back

The truth this server is built to keep visible: the ladder solves the
statements it was measured on, and the byte model does not solve anything the
ladder misses. Both are offered, labelled, so a result is read for what it is.

Transport is newline-delimited JSON-RPC on stdin and stdout, the stdio
transport MCP clients speak. One JSON object per line and nothing else on
stdout: a stray print corrupts the stream, so human text goes to stderr.
"""

import json
import os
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
                return {"solved": True, "round": round_index,
                        "proof": text[:400], "attempts": log_rows,
                        "project": project or "core Lean"}
            if best is None:
                best = (text, result["errors"])
        attempt, errors = best
    return {"solved": False, "round": None, "proof": None,
            "last_attempt": attempt[:200] if attempt else "",
            "last_errors": (errors or [])[:4], "attempts": log_rows,
            "project": project or "core Lean"}


HANDLERS = {"math_status": do_status, "math_check": do_check,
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
        reply(request_id, {"content": [{"type": "text",
                                        "text": json.dumps(payload, indent=2,
                                                           default=str)}]})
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
