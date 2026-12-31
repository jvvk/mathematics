#!/usr/bin/env python3
"""Independent (Claude) construction of the icosahedral fullerene G_{i,j} and its diameter.

Written without reading Codex's code. Builds the geodesic triangulation {3,5+}_{a,b} by laying the Eisenstein
lattice over each face of the icosahedron (exact integer barycentric coordinates), glues points by their exact
barycentric key, joins lattice neighbours (also across face edges, via the three unfolded neighbour faces), and
takes the dual. G_{i,j} has 20(i^2+ij+j^2) vertices; G_{i,j} and G_{j,i} are mirror images (same diameter).

    python3 -I claude_diam.py 1,1 1,5 2,6 ...
"""

from __future__ import annotations

import itertools
import sys
from collections import deque

Pt = tuple[int, int]  # x + y*omega, omega = exp(i pi/3)


def mul(p: Pt, q: Pt) -> Pt:
    (x1, y1), (x2, y2) = p, q
    return (x1 * x2 - y1 * y2, x1 * y2 + x2 * y1 + y1 * y2)


def conj(p: Pt) -> Pt:
    x, y = p
    return (x + y, -y)


def sub(p: Pt, q: Pt) -> Pt:
    return (p[0] - q[0], p[1] - q[1])


def add(p: Pt, q: Pt) -> Pt:
    return (p[0] + q[0], p[1] + q[1])


def norm(p: Pt) -> int:
    x, y = p
    return x * x + x * y + y * y


OMEGA: Pt = (0, 1)
DIRS: list[Pt] = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def icosahedron() -> tuple[int, list[tuple[int, int, int]]]:
    """12 vertices, 20 faces oriented counterclockwise seen from outside."""
    ph = (1 + 5**0.5) / 2
    v = []
    for s1 in (1, -1):
        for s2 in (1, -1):
            v += [(0, s1, s2 * ph), (s1, s2 * ph, 0), (s2 * ph, 0, s1)]
    d = lambda a, b: sum((a[k] - b[k]) ** 2 for k in range(3))
    faces = []
    for a, b, c in itertools.combinations(range(12), 3):
        if all(abs(d(v[x], v[y]) - 4) < 1e-9 for x, y in ((a, b), (b, c), (a, c))):
            u = [v[b][k] - v[a][k] for k in range(3)]
            w = [v[c][k] - v[a][k] for k in range(3)]
            n = (
                u[1] * w[2] - u[2] * w[1],
                u[2] * w[0] - u[0] * w[2],
                u[0] * w[1] - u[1] * w[0],
            )
            cen = [v[a][k] + v[b][k] + v[c][k] for k in range(3)]
            faces.append(
                (a, b, c) if sum(n[k] * cen[k] for k in range(3)) > 0 else (a, c, b)
            )
    assert len(faces) == 20
    return 12, faces


def bary(q: Pt, X: Pt, Y: Pt, N: int) -> tuple[int, int, int] | None:
    """Weights (times N) of q in the CCW equilateral triangle X, Y, X + omega(Y - X); None if outside."""
    e = sub(Y, X)
    z = mul(sub(q, X), conj(e))  # (q - X)/e * N, N = |e|^2
    s, t = z
    if s < 0 or t < 0 or s + t > N:
        return None
    return (N - s - t, s, t)


def geodesic(a: int, b: int) -> tuple[dict, list[set[int]]]:
    _, faces = icosahedron()
    third = {}
    for f in faces:
        for k in range(3):
            third[(f[k], f[(k + 1) % 3])] = f[(k + 2) % 3]
    v: Pt = (a, b)
    N = norm(v)
    P = [(0, 0), v, mul(OMEGA, v)]
    ids: dict = {}

    def key(w: tuple[int, int, int], verts: tuple[int, int, int]) -> int:
        k = frozenset((verts[m], w[m]) for m in range(3) if w[m])
        return ids.setdefault(k, len(ids))

    edges: set[tuple[int, int]] = set()
    R = a + b + 1
    for f in faces:
        A, B, C = f
        charts = [((P[0], P[1]), (A, B, C))]
        for (X, Y), (x, y) in (
            ((P[1], P[0]), (B, A)),
            ((P[2], P[1]), (C, B)),
            ((P[0], P[2]), (A, C)),
        ):
            charts.append(((X, Y), (x, y, third[(x, y)])))
        for px in range(-R, 2 * R):
            for py in range(-R, 2 * R):
                p = (px, py)
                w = bary(p, P[0], P[1], N)
                if w is None:
                    continue
                kp = key(w, (A, B, C))
                # an icosahedron vertex: its neighbours lie in the five closed faces around it, so each face
                # contributes the neighbours inside itself (own chart only); other points may cross an edge
                at_vertex = sum(1 for m in w if m) == 1
                for d in DIRS:
                    q = add(p, d)
                    if at_vertex and bary(q, P[0], P[1], N) is None:
                        continue
                    for (X, Y), verts in charts:
                        wq = bary(q, X, Y, N)
                        if wq is not None:
                            kq = key(wq, verts)
                            edges.add((min(kp, kq), max(kp, kq)))
                            break
                    else:
                        raise AssertionError(
                            "lattice neighbour outside the four charts"
                        )
    adj = [set() for _ in ids]
    for u, w in edges:
        adj[u].add(w)
        adj[w].add(u)
    return ids, adj


def fullerene(i: int, j: int) -> list[list[int]]:
    ids, adj = geodesic(j, i)
    T = i * i + i * j + j * j
    V = len(adj)
    assert V == 10 * T + 2, (V, T)
    degs = sorted(len(s) for s in adj)
    assert degs.count(5) == 12 and degs.count(6) == V - 12, (
        "not a geodesic triangulation"
    )
    tris = set()
    for u in range(V):
        for w in adj[u]:
            if w > u:
                for x in adj[u] & adj[w]:
                    if x > w:
                        tris.add((u, w, x))
    tris = sorted(tris)
    assert len(tris) == 2 * V - 4 == 20 * T, (len(tris), V)
    tid = {t: n for n, t in enumerate(tris)}
    by_edge: dict = {}
    for t in tris:
        for e in ((t[0], t[1]), (t[0], t[2]), (t[1], t[2])):
            by_edge.setdefault(e, []).append(tid[t])
    g = [[] for _ in tris]
    for e, ts in by_edge.items():
        assert len(ts) == 2, e
        g[ts[0]].append(ts[1])
        g[ts[1]].append(ts[0])
    assert all(len(n) == 3 for n in g)
    return g


def diameter(g: list[list[int]]) -> int:
    best = 0
    for s in range(len(g)):
        dist = [-1] * len(g)
        dist[s] = 0
        dq = deque([s])
        while dq:
            u = dq.popleft()
            for w in g[u]:
                if dist[w] < 0:
                    dist[w] = dist[u] + 1
                    dq.append(w)
        best = max(best, max(dist))
    return best


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        i, j = map(int, arg.split(","))
        g = fullerene(i, j)
        print(f"G_{{{i},{j}}} n={len(g)} diam={diameter(g)}", flush=True)
