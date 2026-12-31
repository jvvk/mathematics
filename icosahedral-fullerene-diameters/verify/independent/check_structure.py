#!/usr/bin/env python3
"""Structure pass for the recorded sweep (added at release, 2026-12-31, after the referee review).

check_formula_sweep_j33.txt was produced before graph_and_sources() checked the vertex count and degrees. This
script rebuilds every graph of that sweep through the same graph_and_sources() and runs its assertions (12 vertices
of degree 5, the rest of degree 6, 10T+2 vertices, 20T triangles, every dual vertex of degree 3), without the BFS.

    python3 -B check_structure.py 33   -> one line per graph, exit 1 on any failure; writes check_structure.txt
"""
from __future__ import annotations

import sys

from check_formula import graph_and_sources


def main() -> int:
    if not __debug__:
        raise RuntimeError("Run without -O")
    jmax = int(sys.argv[1])
    pairs = [(i, j) for j in range(1, jmax + 1) for i in range(j + 1)]
    bad = []
    with open("check_structure.txt", "w") as out:
        for i, j in pairs:
            try:
                g, _ = graph_and_sources(i, j)
                line = f"{i} {j} triangles={g.shape[0]} OK"
            except AssertionError as e:
                bad.append((i, j))
                line = f"{i} {j} FAILED {e!r}"
            print(line, flush=True)
            out.write(line + "\n")
        summary = f"checked {len(pairs)} graphs, structure failures {len(bad)}: {bad}"
        print(summary)
        out.write(summary + "\n")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
