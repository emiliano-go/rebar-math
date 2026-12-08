"""Where the files are: one resolver, so no module names one machine.

This repository used to carry two absolute paths, the directory holding the
checkpoints and the Mathlib project. A clone resolved neither, which is what
a reader found when they cloned it: the code, and no model.

Both answer here in one order: an environment variable, then this repository,
then the machine the models were trained on.

    REBAR_MODEL_DIR         checkpoints; default ``models/`` beside this file
    REBAR_MATHLIB_PROJECT   a Mathlib checkout; default ``~/mathlib4``
    REBAR_LEAN              the lean binary; default the elan one

``REBAR_DATA_ROOT`` is accepted as an older name for ``REBAR_MODEL_DIR``.
Nothing here imports torch, so the setup check runs on a bare interpreter.
"""

import os
import shutil
import subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.dirname(HERE)
MODEL_DIR_ENVS = ("REBAR_MODEL_DIR", "REBAR_DATA_ROOT")
DEFAULT_CHECKPOINT = "rebar8_v7.pt"
CHECKPOINTS = ("rebar8_v7.pt", "rebar8_copygate2.pt", "rebar8_copygate.pt",
               "rebar8_v6_clean.pt")


def model_dirs():
    """Every directory a checkpoint may live in, most specific first.

    An environment variable first, then ``models/`` in this repository. There
    is deliberately no third entry: a path belonging to one machine is how a
    clone came to have no model at all.
    """
    out = []
    for name in MODEL_DIR_ENVS:
        value = os.environ.get(name)
        if value:
            out.append(os.path.abspath(os.path.expanduser(value)))
    out.append(os.path.join(REPO_ROOT, "models"))
    return out


def model_dir():
    """The directory the model is read from: the first that exists.

    When none exists this answers the repository's own ``models/``, so the
    error a caller sees points at the path ``prover/setup.py`` fills.
    """
    return next((d for d in model_dirs() if os.path.isdir(d)), model_dirs()[-1])


def ckpt(name=DEFAULT_CHECKPOINT):
    """The first directory holding ``name``, else where it would have to be."""
    for directory in model_dirs():
        path = os.path.join(directory, name)
        if os.path.exists(path):
            return path
    return os.path.join(model_dir(), name)


def present():
    """Which known checkpoints exist, by name."""
    return {name: any(os.path.exists(os.path.join(directory, name))
                      for directory in model_dirs())
            for name in CHECKPOINTS}


def mathlib_project():
    """A Mathlib project directory, or ``""`` when there is none.

    Empty means core Lean: the simple corpora still check, the complex tier
    cannot. A directory counts when it holds ``Mathlib/`` or a lakefile, so a
    half-cloned checkout is reported as absent rather than as ready.
    """
    candidates = [os.environ.get("REBAR_MATHLIB_PROJECT"),
                  os.path.expanduser("~/mathlib4")]
    for candidate in candidates:
        if not candidate or not os.path.isdir(candidate):
            continue
        if (os.path.isdir(os.path.join(candidate, "Mathlib"))
                or os.path.exists(os.path.join(candidate, "lakefile.lean"))
                or os.path.exists(os.path.join(candidate, "lakefile.toml"))):
            return os.path.abspath(candidate)
    return ""


def lean_binary():
    """The Lean binary: the elan one first, then ``PATH``, then ``""``."""
    return _binary("lean")


def lake_binary():
    """The lake binary, resolved the same way."""
    return _binary("lake")


def elan_binary():
    """The elan binary, resolved the same way."""
    return _binary("elan")


def _binary(name):
    elan = os.path.expanduser(os.path.join("~", ".elan", "bin", name))
    if os.path.exists(elan):
        return elan
    return shutil.which(name) or ""


def version(binary):
    """The first line ``binary --version`` prints, or ``""``."""
    if not binary:
        return ""
    try:
        done = subprocess.run([binary, "--version"], capture_output=True,
                              text=True, timeout=60)
    except (OSError, subprocess.SubprocessError):
        return ""
    first = (done.stdout or done.stderr or "").strip().splitlines()
    return first[0] if first else ""


def report():
    """What is installed, and where, as a dictionary.

    The keys are the questions a person asks before a failure: is there a
    checkpoint, is there a Lean, is there a Mathlib, and is that Mathlib
    built (a checkout without ``.lake`` cannot serve an import).
    """
    mathlib = mathlib_project()
    out = {
        "model_dirs": model_dirs(),
        "model_dir": model_dir(),
        "checkpoints": present(),
        "default_checkpoint": ckpt(),
        "lean": lean_binary(),
        "lean_version": version(lean_binary()),
        "lake": lake_binary(),
        "elan": elan_binary(),
        "mathlib": mathlib,
        "mathlib_built": bool(mathlib)
        and os.path.isdir(os.path.join(mathlib, ".lake")),
    }
    out["ready"] = bool(out["checkpoints"][DEFAULT_CHECKPOINT])
    return out


if __name__ == "__main__":
    import json
    print(json.dumps(report(), indent=2, sort_keys=True))
