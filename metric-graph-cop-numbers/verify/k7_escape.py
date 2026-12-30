"""Independent check of the escape step in Proposition 18 (three cops needed on K7).

For the weighting of K7 by cyclic distance (ranks 0, 2, 1), with base A and length errors |e| < 1/10, the robber
at a vertex v with timing slack s = e + eta in [1/10, 1/5) needs a vertex u that is safe against both cops:
d(z, u) >= l(vu) + s. The cops satisfy the invariant d(z, v) >= s, and at least one of them is within 1/5 of v
(otherwise the robber waits). This program checks, in exact rational arithmetic, that such a u always exists.

Cop positions range over every point of every edge. On an edge pj, at distance x from p, the distance to a vertex
w is min(x + d(p, w), l(pj) - x + d(j, w)), a concave piecewise-linear function of x, so "d >= c" holds on an
interval of x and "d < c" on at most two intervals. Either way each condition changes only at the points where
d = c or where the two branches of the min cross. The set of safe vertices is constant between these breakpoints,
and the program evaluates it at every breakpoint and at every midpoint between consecutive breakpoints. It also checks
the two counts used in the proof: a cop within 1/5 of v leaves at least five safe vertices, and any cop leaves at
least two.

Scope: the program samples 17 patterns of length errors, the bases 100 and 1000, and three slacks; it assumes the
near cop is within 1/5 of v, as in the proof. The proof covers all errors below 1/10, all bases A >= 100 and all
slacks in [1/10, 1/5).

Run: python3 -I k7_escape.py   (prints OK and the number of configurations checked; exits 1 on failure)
"""

from __future__ import annotations

import itertools
import random
import sys
from fractions import Fraction as F

N = 7
RANK_BY_CYCLIC_DISTANCE = {1: 0, 2: 2, 3: 1}


def rank(i: int, j: int) -> int:
    k = min((i - j) % N, (j - i) % N)
    return RANK_BY_CYCLIC_DISTANCE[k]


def lengths(A: F, err: dict[tuple[int, int], F]) -> dict[tuple[int, int], F]:
    ell: dict[tuple[int, int], F] = {}
    for i, j in itertools.combinations(range(N), 2):
        ell[(i, j)] = ell[(j, i)] = A + rank(i, j) + err[(i, j)]
    return ell


def vertex_distances(ell: dict[tuple[int, int], F]) -> list[list[F]]:
    d = [[F(0) if i == j else ell[(i, j)] for j in range(N)] for i in range(N)]
    for k in range(
        N
    ):  # Floyd-Warshall: the proof claims every edge is tight; we do not assume it
        for i in range(N):
            for j in range(N):
                d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    return d


def point_dist(x: F, p: int, j: int, L: F, d: list[list[F]], w: int) -> F:
    return min(x + d[p][w], L - x + d[j][w])


def breakpoints(
    p: int, j: int, L: F, d: list[list[F]], targets: list[tuple[int, F]]
) -> list[F]:
    """All x in [0, L] where some min-branch switches or some point_dist crosses a threshold."""
    xs = {F(0), L}
    for w, c in targets:
        a, b = d[p][w], L + d[j][w]  # x + a  and  b - x
        xs.add((b - a) / 2)  # branch switch
        xs.add(c - a)  # x + a = c
        xs.add(b - c)  # b - x = c
    pts = sorted(x for x in xs if 0 <= x <= L)
    out = list(pts)
    for u, v in zip(pts, pts[1:]):
        out.append((u + v) / 2)
    return out


def check(A: F, err: dict[tuple[int, int], F], s: F) -> int:
    ell = lengths(A, err)
    d = vertex_distances(ell)
    for i in range(N):
        for j in range(N):
            if i != j:
                assert d[i][j] == ell[(i, j)], "an edge is not a shortest path"
    count = 0
    for v in range(N):
        exits = [u for u in range(N) if u != v]
        targets = [(u, ell[(v, u)] + s) for u in exits] + [(v, s), (v, F(1, 5))]
        near_masks: set[frozenset[int]] = set()
        all_masks: set[frozenset[int]] = set()
        for p, j in itertools.permutations(range(N), 2):
            L = ell[(p, j)]
            for x in breakpoints(p, j, L, d, targets):
                dv = point_dist(x, p, j, L, d, v)
                if dv < s:  # violates the invariant: not a possible cop position
                    continue
                safe = frozenset(
                    u for u in exits if point_dist(x, p, j, L, d, u) >= ell[(v, u)] + s
                )
                count += 1
                assert len(safe) >= 2, (
                    f"fewer than two safe vertices: v={v} edge={p}{j} x={x}"
                )
                all_masks.add(safe)
                if dv < F(1, 5):
                    assert len(safe) >= 5, (
                        f"near cop blocks two vertices: v={v} edge={p}{j} x={x}"
                    )
                    near_masks.add(safe)
        for m1 in near_masks:
            for m2 in all_masks:
                assert m1 & m2, f"no vertex safe against both cops at v={v}"
    return count


def main() -> None:
    rng = random.Random(20261230)
    slacks = [F(1, 10), F(3, 20), F(1, 5) - F(1, 10**6)]
    error_sets: list[dict[tuple[int, int], F]] = []
    pairs = list(itertools.combinations(range(N), 2))
    error_sets.append({e: F(0) for e in pairs})
    for sign in (1, -1):
        error_sets.append({e: sign * F(999, 10**4) for e in pairs})
    for _ in range(12):
        error_sets.append({e: F(rng.randint(-999, 999), 10**4) for e in pairs})
    # adversarial: errors that shrink the gaps, by rank
    error_sets.append(
        {e: (F(999, 10**4) if rank(*e) == 0 else -F(999, 10**4)) for e in pairs}
    )
    error_sets.append(
        {e: (-F(999, 10**4) if rank(*e) == 2 else F(999, 10**4)) for e in pairs}
    )
    total = 0
    for A in (F(100), F(1000)):
        for err in error_sets:
            for s in slacks:
                total += check(A, err, s)
    print(
        f"OK: {len(error_sets)} error patterns x 2 bases x {len(slacks)} slacks, {total} cop positions checked"
    )


if __name__ == "__main__":
    if not __debug__:
        sys.exit("run without -O: the checks are assert statements")
    try:
        main()
    except AssertionError as exc:
        print("FAIL:", exc)
        sys.exit(1)
