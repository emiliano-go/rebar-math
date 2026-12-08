"""Architecture drift guard: the branch still resolves against the base.

rebar-math copies no core file: it reaches every core module through
``core.py``. This test makes that relationship executable:

  1. every name ``core.__all__`` claims actually resolves, so the seam cannot
     advertise an export the base no longer provides;
  2. every core module the branch imports was loaded from the checkout
     ``core.REBAR`` resolved, so a stale pin or a stray local file cannot
     quietly shadow the core this branch was measured against.

The base is whatever ``core.REBAR`` resolved: the pinned ``vendor/rebar``
submodule when one is checked out, the sibling checkout otherwise, and both
base layouts are searched (``model/`` and the flat root).

Run: python3 model/sync_test.py
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

sys.path.insert(0, HERE)
import core  # noqa: E402

# The checkout the branch actually runs on, not an assumed directory.
REBAR = core.REBAR

# The modules this branch takes from the base rather than owning.
CORE_MODULES = ["copyfix2", "v5", "v6", "v7", "rebarloop"]

FAILS = []


def gate(name, ok, detail=""):
    print("%s %s %s" % ("PASS" if ok else "FAIL", name, detail))
    if not ok:
        FAILS.append(name)


def main():
    print("BASE %s (%s)" % (REBAR, core.REBAR_SOURCE))

    missing = [n for n in core.__all__ if not hasattr(core, n)]
    gate("every seam export resolves", not missing, ",".join(missing))

    outside = []
    for name in CORE_MODULES:
        mod = sys.modules.get(name)
        if mod is None:
            outside.append("%s (not imported)" % name)
            continue
        path = os.path.abspath(getattr(mod, "__file__", "") or "")
        if not path.startswith(REBAR + os.sep):
            outside.append("%s -> %s" % (name, path))
    gate("every core module loads from the resolved base", not outside,
         "; ".join(outside))

    total = 2
    print("SYNC-DONE %d/%d" % (total - len(FAILS), total))
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
