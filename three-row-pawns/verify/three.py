"""Row/column subset-removal game ("removing pawns", MO 186096) on 3 x n boards.

A position is a multiset of columns; each column is a subset of the 3 rows (bitmask 1..7; empty columns dropped).
Moves: (column) replace one column T by a proper subset of T; (row r) choose a nonempty set of columns containing r
and delete r from each. Normal play. State = counts c[1..7], canonical under the 6 row permutations.
Usage: python3 three.py NMAX   -> Grundy value of the full 3 x n board, and the winning first moves for small n.
"""
from __future__ import annotations

import sys
from functools import lru_cache
from itertools import permutations, product

sys.setrecursionlimit(1_000_000)
PERMS = [p for p in permutations(range(3))]


def permute_mask(t: int, p: tuple[int, ...]) -> int:
    return sum(1 << p[i] for i in range(3) if t >> i & 1)


PMAP = [[permute_mask(t, p) for t in range(8)] for p in PERMS]


def canon(c: tuple[int, ...]) -> tuple[int, ...]:
    best = None
    for pm in PMAP:
        d = [0] * 8
        for t in range(1, 8):
            d[pm[t]] += c[t]
        tt = tuple(d)
        if best is None or tt < best:
            best = tt
    return best


def successors(c: tuple[int, ...]):
    out = set()
    # column moves
    for t in range(1, 8):
        if c[t]:
            s = (t - 1) & t
            while True:
                if s != t:
                    d = list(c); d[t] -= 1; d[s] += 1; d[0] = 0
                    out.add(canon(tuple(d)))
                if s == 0:
                    break
                s = (s - 1) & t
    # row moves
    for r in range(3):
        types = [t for t in range(1, 8) if t >> r & 1 and c[t]]
        for ks in product(*[range(c[t] + 1) for t in types]):
            if sum(ks) == 0:
                continue
            d = list(c)
            for t, k in zip(types, ks):
                d[t] -= k; d[t & ~(1 << r)] += k
            d[0] = 0
            out.add(canon(tuple(d)))
    return out


@lru_cache(maxsize=None)
def grundy(c: tuple[int, ...]) -> int:
    gs = {grundy(s) for s in successors(c)}
    g = 0
    while g in gs:
        g += 1
    return g


if __name__ == "__main__":
    for n in range(1, int(sys.argv[1]) + 1):
        start = canon(tuple([0] * 7 + [n]))
        g = grundy(start)
        wins = sorted(s for s in successors(start) if grundy(s) == 0)
        print(n, "grundy", g, "states", grundy.cache_info().currsize, "winning moves", wins[:6], flush=True)
