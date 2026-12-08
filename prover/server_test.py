"""The reply a model reads: prose, not a payload.

A math tool's result lands in a conversation, so this suite holds the wire
format to that job:

  1. every reply is a marked-up summary in sentences, never a JSON dump, and
     the fields still arrive in ``structuredContent``;
  2. the summary names the thing that produced it, which rung or which round,
     and never a temporary file name;
  3. a failure says what failed and quotes the diagnostics, because the model
     has to explain it to somebody.

The first group runs anywhere. The end-to-end group spawns the server over
stdio and needs Lean, so it reports itself skipped when there is none rather
than failing on a machine that never had a toolchain.

Run: python3 prover/server_test.py
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import server  # noqa: E402

FAILS = []
TOTAL = [0]


def gate(name, ok, detail=""):
    print("%s %s %s" % ("PASS" if ok else "FAIL", name, detail))
    TOTAL[0] += 1
    if not ok:
        FAILS.append(name)


PROVE_MISS = {
    "statement": "theorem t (n : Nat) : n + 0 = n", "rounds": 2,
    "candidates": 2, "solved": False, "round": None, "proof": None,
    "project": "core Lean",
    "attempts": [
        {"round": 1, "candidate": 0, "copy_hits": 37, "generated": "   ",
         "ok": False, "errors": ["/tmp/x7.lean:2:3: error: unexpected end of input"]},
        {"round": 2, "candidate": 0, "copy_hits": 12, "generated": "def",
         "ok": False, "errors": ["/tmp/x7.lean:2:3: error: unexpected token"]},
    ],
    "last_attempt": "def",
    "last_errors": ["/tmp/x7.lean:2:3: error: unexpected token"],
}

PROVE_HIT = {
    "statement": "theorem t (n : Nat) : n + 0 = n", "rounds": 1,
    "candidates": 2, "solved": True, "round": 1, "proof": "rfl",
    "source": "theorem t (n : Nat) : n + 0 = n := rfl",
    "project": "core Lean", "attempts": [],
}

CHECK_OK = {"ok": True, "errors": [], "warnings": [], "project": "",
            "seconds": 0.4}

LADDER_MISS = {
    "statement": "theorem t (n : Nat) : n * n = n", "solved": False,
    "rung": None, "tried": 2, "seconds": 0.2, "project": "",
    "rungs": [{"name": "rfl", "tactic": "rfl", "ok": False, "seconds": 0.1,
               "errors": []},
              {"name": "simp", "tactic": "simp n", "ok": False, "seconds": 0.1,
               "errors": ["/tmp/y.lean:1:1: error: simp made no progress"]}],
}


def render(name, payload):
    return server.RENDERERS[name](payload)


def mcp_calls(requests):
    """One server process, the given requests, the matching answers."""
    proc = subprocess.Popen([sys.executable, os.path.join(HERE, "server.py")],
                            cwd=ROOT, stdin=subprocess.PIPE,
                            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                            text=True)
    answers = []
    try:
        for index, (method, params) in enumerate(requests, start=1):
            proc.stdin.write(json.dumps({"jsonrpc": "2.0", "id": index,
                                         "method": method,
                                         "params": params}) + "\n")
            proc.stdin.flush()
            while True:
                line = proc.stdout.readline()
                if not line:
                    raise RuntimeError("server closed on %s" % method)
                answer = json.loads(line)
                if answer.get("id") == index:
                    answers.append(answer)
                    break
    finally:
        proc.stdin.close()
        proc.wait(timeout=30)
    return answers


def main():
    # -- format, which needs nothing installed ------------------------------
    miss = render("math_prove", PROVE_MISS)
    gate("failure names the loop and the counts",
         miss.startswith("Not solved after 2 rounds of 2 candidates."), miss[:60])
    gate("failure tabulates the rounds", "| round | candidates |" in miss)
    gate("failure says what was blank", "Whitespace only" in miss)
    gate("failure quotes the last attempt", "def" in miss)
    gate("failure carries no temp path", ".lean:" not in miss)

    hit = render("math_prove", PROVE_HIT)
    gate("success gives the theorem", "theorem t (n : Nat)" in hit
         and "```lean" in hit, hit.splitlines()[0])

    ladder = render("math_ladder", LADDER_MISS)
    gate("failure lists every rung", "`rfl`, `simp`" in ladder)
    gate("failure quotes the last rung", "simp made no progress" in ladder)
    gate("failure carries no temp path", ".lean:" not in ladder)

    check = render("math_check", CHECK_OK)
    gate("a pass reads as a sentence", check.startswith("Compiles against"),
         check)

    blobs = [render(name, payload) for name, payload in
             [("math_prove", PROVE_MISS), ("math_prove", PROVE_HIT),
              ("math_ladder", LADDER_MISS), ("math_check", CHECK_OK),
              ("math_status", {"ready": True, "default_checkpoint": "m.pt",
                               "lean": "/l", "lean_version": "x",
                               "mathlib": None, "mathlib_built": False})]]
    gate("no reply is a JSON dump",
         all(not one.lstrip().startswith("{") for one in blobs))

    gate("diagnostics lose the temp name",
         server.tidy("/tmp/x7.lean:2:3: error: boom") == "error: boom",
         server.tidy("/tmp/x7.lean:2:3: error: boom"))
    gate("a version is bare",
         server.version_number("Lean (version 4.36.0, x86_64, commit abc)")
         == "4.36.0")
    gate("no project is core Lean", server.project_label(None) == "core Lean")
    gate("plural agrees", server.plural(1, "round") == "1 round"
         and server.plural(2, "round") == "2 rounds")

    refusal = server.text_unread({"question": "the limit of sine x over x is one",
                                  "unknown": ["limit", "sine", "over"]})
    gate("a refusal separates a known word from an unknown shape",
         "`limit` is a word I read" in refusal and "`sine`" in refusal
         and "not symbols this catalogue knows" in refusal, refusal)

    shaped = server.text_unread(
        {"question": "the sum of the first n even numbers is n squared",
         "unknown": ["first", "even", "numbers", "sum"]})
    gate("a known word points at the shape it does read",
         "`sum` is a word I read" in shaped
         and "the first $n$ odd numbers" in shaped, shaped[:90])

    # -- end to end, which needs Lean ---------------------------------------
    try:
        import rebar_paths
        have_lean = bool(rebar_paths.lean_binary())
    except Exception:  # noqa: BLE001 - a broken install is still a skip
        have_lean = False

    if not have_lean:
        gate("end to end (skipped, no Lean)", True, "no toolchain here")
    else:
        answers = mcp_calls([
            ("initialize", {"protocolVersion": "2025-06-18"}),
            ("tools/list", {}),
            ("tools/call", {"name": "math_check",
                            "arguments": {"source": "theorem t : 1 = 1 := rfl"}}),
            ("tools/call", {"name": "math_ladder",
                            "arguments": {"statement": "theorem t (n : Nat) : n + 0 = n"}}),
            ("tools/call", {"name": "math_ask",
                            "arguments": {"question": "is n times 1 still n?"}}),
            ("tools/call", {"name": "math_ask",
                            "arguments": {"question": "what is the colour of the sky"}}),
            ("tools/call", {"name": "math_ask",
                            "arguments": {"question": "the sum of the first n "
                                                      "odd numbers is n squared"}}),
        ])
        tools = answers[1]["result"]["tools"]
        names = sorted(one["name"] for one in tools)
        gate("five tools are served",
             names == ["math_ask", "math_check", "math_ladder", "math_prove",
                       "math_status"],
             ",".join(names))
        gate("every tool describes itself",
             all(len(one.get("description", "")) > 40 for one in tools))

        check = answers[2]["result"]
        gate("a compiled source reads as a sentence",
             check["content"][0]["text"].startswith("Compiles against"),
             check["content"][0]["text"][:60])
        gate("the fields come back as data",
             check.get("structuredContent", {}).get("ok") is True)

        ladder = answers[3]["result"]
        text = ladder["content"][0]["text"]
        gate("a closed goal shows the theorem", "```lean" in text, text[:60])
        gate("the ladder's fields survive",
             ladder.get("structuredContent", {}).get("solved") is True)

        spoken = answers[4]["result"]
        voice = spoken["content"][0]["text"]
        gate("a spoken question quotes its reading",
             "I read that as" in voice and "$n \\cdot 1 = n$" in voice,
             voice[:70])
        gate("a spoken question comes back checked",
             spoken.get("structuredContent", {}).get("solved") is True
             and "Closed by" in voice)
        gate("the reading travels as data",
             spoken.get("structuredContent", {}).get("chosen", {})
             .get("statement") == "theorem claim (n : Nat) : n * 1 = n")

        refused = answers[5]["result"]
        denial = refused["content"][0]["text"]
        gate("a refusal names the unread word",
             "`colour`" in denial and "`sky`" in denial, denial[:80])
        gate("a refusal is not a silent pass",
             refused.get("structuredContent", {}).get("solved") is None)

        induction = answers[6]["result"]
        proved = induction["content"][0]["text"]
        gate("an induction shape comes back closed",
             induction.get("structuredContent", {}).get("solved") is True
             and "induction n with" in proved, proved[-140:])
        gate("the carried proof is named as the reason",
             induction.get("structuredContent", {}).get("via") == "catalogue"
             and "catalogue's proof closes it" in proved)
        gate("a carried proof is not searched for first",
             "did not close it" not in proved and not
             induction.get("structuredContent", {}).get("rungs"))

    total = TOTAL[0]
    print("SERVER-DONE %d/%d" % (total - len(FAILS), total))
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
