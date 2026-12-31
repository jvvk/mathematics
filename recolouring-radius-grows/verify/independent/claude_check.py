"""Claude's independent check of the H_m counterexample (Codex r1, 2026-12-31). Shares no code with Codex's scripts.

H_m: path v_0..v_{2m-1}; a adjacent to odd v_i, b adjacent to even v_i; a, b nonadjacent.
(1) Eccentricity in C_3(H_m) of T (a and even path vertices colour 0; b and odd path vertices colour 1), by BFS over all
    proper 3-colourings; also confirms C_3 is connected (BFS reaches every proper 3-colouring).
(2) Escape time: from the path colouring v_i -> i mod 3 with a = b = colour 3 (four colours), the least number of path
    moves (path restricted to colours 0,1,2, since a, b keep colour 3) until a or b can move, i.e. until the odd or
    the even path vertices miss one of 0,1,2. Compared with C(m-1, 2).
"""
from __future__ import annotations
import sys
from collections import deque
from math import comb

def graph(m: int) -> tuple[int, list[list[int]]]:
    n = 2 * m + 2; a, b = 2 * m, 2 * m + 1
    adj: list[list[int]] = [[] for _ in range(n)]
    def e(u: int, v: int) -> None: adj[u].append(v); adj[v].append(u)
    for i in range(2 * m - 1): e(i, i + 1)
    for i in range(2 * m): e(i, a if i % 2 else b)
    return n, adj

def count_c3(m: int) -> int:
    """Proper 3-colourings of H_m by a transfer count over the path, for each pair of colours of a and b."""
    total = 0
    for ca in range(3):
        for cb in range(3):
            ok = lambda i, k: k != (ca if i % 2 else cb)
            w = [1 if ok(0, k) else 0 for k in range(3)]
            for i in range(1, 2 * m):
                w = [sum(w[l] for l in range(3) if l != k) if ok(i, k) else 0 for k in range(3)]
            total += sum(w)
    return total

def ecc_c3(m: int) -> tuple[int, int, int]:
    n, adj = graph(m)
    T = tuple([0 if i % 2 == 0 else 1 for i in range(2 * m)] + [0, 1])
    assert all(T[u] != T[v] for u in range(n) for v in adj[u])
    dist = {T: 0}; q = deque([T])
    while q:
        c = q.popleft()
        for v in range(n):
            used = {c[u] for u in adj[v]}
            for k in range(3):
                if k != c[v] and k not in used:
                    d = c[:v] + (k,) + c[v + 1:]
                    if d not in dist: dist[d] = dist[c] + 1; q.append(d)
    return count_c3(m), len(dist), max(dist.values())

def escape(m: int) -> int:
    L = 2 * m
    start = tuple(i % 3 for i in range(L))
    def free(c: tuple[int, ...]) -> bool:
        return len({c[i] for i in range(0, L, 2)}) < 3 or len({c[i] for i in range(1, L, 2)}) < 3
    dist = {start: 0}; q = deque([start])
    while q:
        c = q.popleft()
        if free(c): return dist[c]
        for v in range(L):
            nb = {c[u] for u in (v - 1, v + 1) if 0 <= u < L}
            for k in range(3):
                if k != c[v] and k not in nb:
                    d = c[:v] + (k,) + c[v + 1:]
                    if d not in dist: dist[d] = dist[c] + 1; q.append(d)
    raise AssertionError("never free")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for m in range(2, 11):
        s = escape(m); print(f"m={m}: escape {s}, C(m-1,2) = {comb(m - 1, 2)}", flush=True)
        assert s == comb(m - 1, 2)
    N, R, E = ecc_c3(10)
    print(f"H_10: proper 3-colourings {N}, reached from T {R}, ecc_C3(T) = {E}")
    assert N == R == 106272 and E == 33
    print(f"rad C_3(H_10) <= {E} < {comb(9, 2) + 2} <= rad C_4(H_10)")
