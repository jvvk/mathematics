"""Negative controls for the closure (Section 4 of the paper).

Each of the 17 x 7 = 119 single-entry changes of Table 1, and the deletion of each of the three exceptions,
must produce reachable states with a cyclic meeting order or fewer than 7 faces (or a word p missing from the
table). Uses closure.py.
"""
from __future__ import annotations

import contextlib
import io
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import closure as C  # noqa: E402


def fails() -> bool:
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            C.main()
    except AssertionError as e:
        return "failing states" in str(e)
    return False


base, excs, keys = dict(C.TABLE), dict(C.EXC), list(C.EXC_KEYS)
with contextlib.redirect_stdout(io.StringIO()):
    C.main()  # control: the unchanged rules must pass (any assertion propagates)
survivors, tried = [], 0
for p in base:
    for alt in (format(v, "03b") for v in range(8)):
        if alt == base[p]:
            continue
        C.TABLE[p] = alt
        tried += 1
        if not fails():
            survivors.append((p, alt))
        C.TABLE[p] = base[p]
for key in keys:
    del C.EXC[key]
    C.EXC_KEYS[:] = sorted(C.EXC)
    tried += 1
    if not fails():
        survivors.append(("drop", key))
    C.EXC[key] = excs[key]
    C.EXC_KEYS[:] = keys
print(f"{tried} altered rule sets, all rejected" if not survivors else f"survivors: {survivors}")
assert tried == 122 and not survivors
