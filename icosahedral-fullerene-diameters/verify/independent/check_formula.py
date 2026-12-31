#!/usr/bin/env python3
"""Claude's independent check of Codex's diameter formula for G_{i,j} (route r1, 2026-12-30).

Graph: claude_diam.py (Claude's own construction, written before Codex's formula round). Diameter: exact BFS
(scipy csgraph) from every fullerene vertex whose dual triangle touches the closed icosahedron face 0. The
rotation group of the icosahedron (order 60) acts on G_{i,j} and is transitive on the 20 faces, so every vertex
orbit meets that set and the maximum eccentricity over it is the diameter.

    python3 check_formula.py JMAX [extra i,j ...]  -> progress lines + summary; writes check_formula.out
"""

from __future__ import annotations

import sys
import time

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import shortest_path

import claude_diam as cd


def formula(i: int, j: int) -> int:
    """Codex route r1 formula, transcribed by Claude from checks/route-r1.md."""
    if i == 0:
        return (
            6 * j - 1
        )  # Andova-Skrekovski 4i + 6j - 1 at i = 0 (Codex's j >= 3i branch gives the same)
    if j == i:
        return 10 * i - 1
    if j >= 3 * i:
        return 2 * i + 6 * j - 1
    n = min(8 * i + 18 * j + 1, 16 * i + 14 * j - 1) - (
        1 if j in (2 * i - 1, 2 * i) else 0
    )
    return max(6 * i + 4 * j, 2 * i + 6 * j, n // 3)


def graph_and_sources(i: int, j: int) -> tuple[csr_matrix, np.ndarray]:
    _, faces = cd.icosahedron()
    f0 = set(faces[0])
    ids, adj = cd.geodesic(j, i)
    inface0 = {idx for key, idx in ids.items() if {v for v, _ in key} <= f0}
    V = len(adj)
    T = i * i + i * j + j * j
    assert V == 10 * T + 2, (V, T)
    degs = sorted(len(s) for s in adj)
    assert degs.count(5) == 12 and degs.count(6) == V - 12, "not a geodesic triangulation"
    tris = sorted(
        (u, w, x)
        for u in range(V)
        for w in adj[u]
        if w > u
        for x in adj[u] & adj[w]
        if x > w
    )
    assert len(tris) == 20 * (i * i + i * j + j * j)
    by_edge: dict = {}
    for n, t in enumerate(tris):
        for e in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2])):
            by_edge.setdefault(e, []).append(n)
    rows, cols = [], []
    for ts in by_edge.values():
        assert len(ts) == 2
        rows += ts
        cols += ts[::-1]
    g = csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(len(tris), len(tris)))
    assert (np.diff(g.indptr) == 3).all()
    src = np.array([n for n, t in enumerate(tris) if any(v in inface0 for v in t)])
    return g, src


def diameter(i: int, j: int) -> int:
    g, src = graph_and_sources(i, j)
    best = 0
    for k in range(0, len(src), 256):
        d = shortest_path(g, unweighted=True, indices=src[k : k + 256])
        best = max(best, int(d.max()))
    return best


def main() -> int:
    jmax = int(sys.argv[1])
    pairs = [(i, j) for j in range(1, jmax + 1) for i in range(j + 1)]
    pairs += [tuple(map(int, a.split(","))) for a in sys.argv[2:]]
    bad = []
    with open("check_formula.out", "w") as out:
        for i, j in pairs:
            t = time.time()
            d, f = diameter(i, j), formula(i, j)
            line = f"{i} {j} bfs={d} formula={f} {'OK' if d == f else 'MISMATCH'} {time.time() - t:.1f}s"
            print(line, flush=True)
            out.write(line + "\n")
            out.flush()
            if d != f:
                bad.append((i, j, d, f))
        summary = f"checked {len(pairs)} graphs, mismatches {len(bad)}: {bad}"
        print(summary)
        out.write(summary + "\n")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
