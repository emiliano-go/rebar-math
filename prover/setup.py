"""Check, and optionally install, everything the math model needs.

A clone carries the weights: ``models/rebar8_v7.pt`` is 12 MB and committed,
so there is no download step for the model itself. What a clone does not
carry is a Lean toolchain, and optionally Mathlib. This reports both, with
the command that fixes each one.

    python3 prover/setup.py            report; exit 1 if the model or Lean is missing
    python3 prover/setup.py --smoke    also compile a theorem and generate a few bytes
    python3 prover/setup.py --venv     create .venv and install torch there
    python3 prover/setup.py --lean     install Lean through elan into ~/.elan
    python3 prover/setup.py --mathlib  clone Mathlib and fetch its cache (slow, large)
    python3 prover/setup.py --json     machine readable

``math_check`` needs Lean only. ``math_prove`` needs the model, which needs
torch, which is what ``--venv`` installs.
"""

import argparse
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "corpus"))
sys.path.insert(0, os.path.join(ROOT, "model"))

import rebar_paths  # noqa: E402

SMOKE = "theorem rebar_smoke (n : Nat) : n + 0 = n := rfl\n"
SMOKE_PROMPT = ("-- Lean 4, core only, no Mathlib.\n"
                "theorem rebar_smoke (n : Nat) : n + 0 = n := rfl\n"
                "theorem rebar_smoke_two (n : Nat) : n * 1 = n :=")
ELAN_INSTALL = ("curl https://raw.githubusercontent.com/leanprover/elan/master/"
                "elan-init.sh -sSf | sh -s -- -y --no-modify-path")
CORPORA = ("mathdata.py", "mathbook.py", "mathcomplex.py", "mathlemma.py")


def human(size):
    """A byte count as the shortest unit that keeps it readable."""
    value = float(size)
    for unit in ("B", "kB", "MB", "GB"):
        if value < 1024 or unit == "GB":
            return ("%d %s" % (value, unit)) if unit == "B" else (
                "%.1f %s" % (value, unit))
        value /= 1024


class Step(object):
    """One line of the checklist: what was asked, what was found, how to fix it."""

    def __init__(self, name, ok, detail, fix="", required=True):
        self.name = name
        self.ok = ok
        self.detail = detail
        self.fix = fix
        self.required = required

    def as_dict(self):
        return {"name": self.name, "ok": self.ok, "detail": self.detail,
                "fix": self.fix, "required": self.required}


def check_model():
    path = rebar_paths.ckpt()
    if os.path.exists(path):
        return Step("model checkpoint", True, "%s, %s" % (
            os.path.relpath(path, ROOT), human(os.path.getsize(path))))
    return Step("model checkpoint", False, "missing at %s" % path,
                "git checkout -- models  (the weights ship in the repository)")


def check_torch():
    try:
        import torch  # noqa: F401
    except Exception as exc:  # ImportError, or a broken install
        return Step("torch", False, "%s: %s" % (type(exc).__name__, exc),
                    "python3 prover/setup.py --venv", required=False)
    import torch
    return Step("torch", True, torch.__version__)


def check_lean():
    binary = rebar_paths.lean_binary()
    if not binary:
        return Step("lean", False, "not found", ELAN_INSTALL)
    return Step("lean", True, "%s (%s)" % (rebar_paths.version(binary), binary))


def check_mathlib():
    project = rebar_paths.mathlib_project()
    if not project:
        return Step("mathlib", False, "not found (simple corpora still work)",
                    "python3 prover/setup.py --mathlib", required=False)
    built = os.path.isdir(os.path.join(project, ".lake"))
    return Step("mathlib", built, "%s%s" % (
        project, "" if built else " (checkout, no .lake yet)"),
        "cd %s && lake exe cache get" % project, required=False)


def check_corpora():
    missing = [name for name in CORPORA
               if not os.path.exists(os.path.join(ROOT, "corpus", name))]
    return Step("corpora", not missing,
                "all present" if not missing else "missing " + ", ".join(missing))


def smoke_lean():
    """Compile one trivial theorem: the oracle that everything else is judged by."""
    import leancheck
    t0 = time.time()
    result = leancheck.compile_lean(SMOKE, timeout=180)
    seconds = time.time() - t0
    if result["ok"]:
        return Step("lean compiles a theorem", True,
                    "rfl accepted in %.1f s" % seconds)
    return Step("lean compiles a theorem", False,
                " ".join(result["errors"])[:160] or "no diagnostic",
                "check that the toolchain matches the Mathlib, if you installed one")


def smoke_model():
    """Load the checkpoint and generate a few bytes, which is the whole point."""
    try:
        import torch
        import core
        import mathrepair
    except Exception as exc:
        return Step("model generates", False, "%s: %s" % (type(exc).__name__, exc),
                    "python3 prover/setup.py --venv", required=False)
    t0 = time.time()
    model, _ck = core.load_model(rebar_paths.ckpt(), dev="cpu")
    loaded = time.time() - t0
    t0 = time.time()
    text, hits = mathrepair.sample(model, SMOKE_PROMPT, 24, "cpu", 0, 0.9, 0)
    seconds = time.time() - t0
    return Step("model generates", True,
                "%d bytes in %.1f s, load %.1f s, copy hits %d: %r"
                % (len(text), seconds, loaded, hits, text[:40]))


def install_venv():
    """A private interpreter with torch, so the machine stays untouched."""
    path = os.path.join(ROOT, ".venv")
    if not os.path.exists(path):
        subprocess.run([sys.executable, "-m", "venv", path], check=True)
    python = os.path.join(path, "bin", "python")
    subprocess.run([python, "-m", "pip", "install", "--upgrade", "pip"],
                   check=False)
    subprocess.run([python, "-m", "pip", "install", "torch", "numpy",
                    "--index-url", "https://download.pytorch.org/whl/cpu"],
                   check=True)
    return python


def install_lean():
    print("running: %s" % ELAN_INSTALL, flush=True)
    return subprocess.run(["sh", "-c", ELAN_INSTALL]).returncode == 0


def install_mathlib():
    project = os.path.expanduser("~/mathlib4")
    if not os.path.isdir(project):
        subprocess.run(["git", "clone", "--depth", "1",
                        "https://github.com/leanprover-community/mathlib4.git",
                        project], check=True)
    return subprocess.run([rebar_paths.lake_binary(), "exe", "cache", "get"],
                          cwd=project).returncode == 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--smoke", action="store_true",
                    help="also compile a theorem and generate bytes")
    ap.add_argument("--venv", action="store_true", help="create .venv with torch")
    ap.add_argument("--lean", action="store_true", help="install Lean through elan")
    ap.add_argument("--mathlib", action="store_true",
                    help="clone Mathlib and fetch its cache (slow, several GB)")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)

    if args.lean:
        install_lean()
    if args.mathlib:
        install_mathlib()
    if args.venv:
        python = install_venv()
        print("interpreter: %s" % python, flush=True)
        # Hand over to the interpreter just built, so the report describes the
        # environment the tools will run in rather than the one that started
        # this check and cannot see the torch it just installed. Compared as
        # paths, not as real ones: a venv's bin/python symlinks to the same
        # system binary, so resolving both would hide the difference.
        if os.path.abspath(python) != os.path.abspath(sys.executable):
            rest = [a for a in (argv if argv is not None else sys.argv[1:])
                    if a != "--venv"]
            os.execv(python, [python, os.path.abspath(__file__)] + rest)

    steps = [check_model(), check_lean(), check_torch(), check_mathlib(),
             check_corpora()]
    if args.smoke:
        steps.append(smoke_lean())
        steps.append(smoke_model())

    failed = [s for s in steps if not s.ok and s.required]
    if args.json:
        print(json.dumps({"steps": [s.as_dict() for s in steps],
                          "ready": not failed}, indent=2))
        return 1 if failed else 0

    width = max(len(s.name) for s in steps)
    for step in steps:
        print("%-*s  %-8s %s" % (width, step.name,
                                 "ok" if step.ok else
                                 ("missing" if step.required else "optional"),
                                 step.detail))
        if not step.ok and step.fix:
            print("%-*s  %-8s fix: %s" % (width, "", "", step.fix))
    print()
    if failed:
        print("not ready: %s" % ", ".join(s.name for s in failed))
        print("the model ships in models/; Lean is what a clone has to install")
        return 1
    print("ready: the model, Lean and the corpora are in place")
    return 0


if __name__ == "__main__":
    sys.exit(main())
