"""The Lean oracle: compile a snippet, return structured diagnostics.

The elan-managed toolchain lives in ``~/.elan/bin`` - deliberately not on
this process's PATH (the host's ``/usr/bin/elan`` is the ELAN annotation
app, a different program entirely), so the binary is resolved by path.
By default the oracle is core Lean (no imports), which bounds those
corpora to Nat / Bool / Prop / List basics (see mathdata.py). Pass
``project=/tmp/mathlib4`` and the same source is checked with
``lake env lean`` inside that project, so ``import Mathlib`` resolves and
the calculus / real-analysis tier (mathcomplex.py) can be verified too.

``compile_lean`` writes the source to a temp file, runs ``lean`` on it,
and returns:

    {"ok": bool, "available": bool, "errors": [str], "exit": int,
     "seconds": float, "raw": str}

Warnings never fail a candidate; only ``error:`` diagnostics do. ``raw``
keeps Lean's own output, with its file and line prefixes intact, so a
caller that compiles several attempts in one file can map each diagnostic
back to the declaration that produced it (see bench_close.py).
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, os.pardir, "model"))
from rebar_paths import mathlib_project  # noqa: E402

ELAN_LEAN = os.path.expanduser("~/.elan/bin/lean")
ERROR_RE = re.compile(r"^(?P<file>.*?):\d+:\d+: error: (?P<msg>.*)$")
WARN_RE = re.compile(r"^(?P<file>.*?):\d+:\d+: warning: (?P<msg>.*)$")


def default_project():
    """The local Mathlib project, or ``None`` for core Lean.

    The tiers that begin ``import Mathlib`` need one; the simple tiers must
    not have one, since Mathlib redeclares names they use. A caller asks for
    what it wants by passing ``project``; this answers the common case, the
    Mathlib named by ``REBAR_MATHLIB_PROJECT`` or cloned beside this repo.
    """
    return mathlib_project() or None


def lean_binary():
    if os.path.exists(ELAN_LEAN):
        return ELAN_LEAN
    return shutil.which("lean")


PLACEHOLDER_RE = re.compile(r"\b(sorry|admit)\b")


def compile_lean(src, timeout=120, project=None):
    """Compile one Lean source string. Never raises on Lean errors.

    ``project`` names a lake project (the Mathlib clone) whose environment
    provides the imports; without it the file is checked by bare ``lean``.
    A source that uses ``sorry`` or ``admit`` is never accepted: Lean only
    warns about those, so a placeholder would otherwise read as a proof.
    """
    bin_ = lean_binary()
    if bin_ is None:
        return {"ok": False, "available": False, "exit": -1,
                "errors": ["lean toolchain not found (expected %s)"
                           % ELAN_LEAN],
                "raw": "", "seconds": 0.0}
    fd, path = tempfile.mkstemp(suffix=".lean")
    with os.fdopen(fd, "w", encoding="utf-8") as fh:
        fh.write(src)
    if project is None:
        cmd, cwd, extra_env = [bin_, path], None, {}
    else:
        # prefer a cached LEAN_PATH: calling lean directly is both faster and
        # immune to lake's intermittent dependency-resolution failures when
        # two processes share the workspace
        cache = os.path.join(project, ".leanpath")
        if os.path.exists(cache):
            with open(cache, encoding="utf-8") as fh:
                extra_env = {"LEAN_PATH": fh.read().strip()}
            cmd, cwd = [bin_, path], project
        else:
            lake = os.path.expanduser("~/.elan/bin/lake")
            cmd, cwd, extra_env = [lake, "env", "lean", path], project, {}
    t0 = time.time()
    run_env = lean_env()
    run_env.update(extra_env)
    try:
        for attempt in range(2):
            r = subprocess.run(cmd, capture_output=True, text=True,
                               timeout=timeout, env=run_env, cwd=cwd)
            text = r.stdout + r.stderr
            errors, warnings = parse_diagnostics(text, path)
            if r.returncode == 0 or errors:
                break
            # a lake workspace shared by two processes can fail without a
            # parsable diagnostic; retry once, then report the raw line
            if attempt == 0:
                time.sleep(2.0)
        if r.returncode != 0 and not errors:
            tail = [ln for ln in text.strip().splitlines() if ln.strip()]
            errors.append("lean exited %d without a parsable diagnostic: %s"
                          % (r.returncode, (tail[-1] if tail else "no output")[:160]))
        if PLACEHOLDER_RE.search(src):
            errors.append("placeholder proof (sorry/admit) - not accepted")
        ok = r.returncode == 0 and not errors
        return {"ok": ok, "available": True, "exit": r.returncode,
                "errors": errors, "warnings": warnings,
                "raw": text, "seconds": time.time() - t0}
    except subprocess.TimeoutExpired:
        return {"ok": False, "available": True, "exit": -9,
                "errors": ["lean timed out after %ds" % timeout],
                "warnings": [], "raw": "", "seconds": time.time() - t0}
    finally:
        os.unlink(path)


def lean_env():
    """A minimal environment with the elan bin dir on PATH.

    Lean shells out to its own tools; keeping ~/.elan/bin first lets it
    find them without inheriting anything unusual from the caller.
    """
    env = dict(os.environ)
    elan_bin = os.path.dirname(ELAN_LEAN)
    env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")
    return env


def parse_diagnostics(text, path):
    errors, warnings = [], []
    for line in text.splitlines():
        m = ERROR_RE.match(line)
        if m:
            errors.append(m.group("msg"))
            continue
        w = WARN_RE.match(line)
        if w:
            warnings.append(w.group("msg"))
            continue
        if "error:" in line and not line.startswith(" "):
            errors.append(line.strip())
    return errors, warnings


if __name__ == "__main__":
    r = compile_lean("theorem t : 2 + 2 = 4 := rfl\n")
    print(r)
    r2 = compile_lean("theorem t : 2 + 2 = 4 := by nonsense\n")
    print(r2["ok"], r2["errors"][:1])
