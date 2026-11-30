"""Exact least and most numbers of moves of Stanley's averaging procedure from {1..n}.

A move picks two values a != b of the same parity (with multiplicity) and replaces them by two copies of (a+b)/2.
States are sorted tuples; memoised recursion over the (finite, acyclic) state graph.
Usage: python3 -I extremes.py NMAX   (prints n, min, max, number of reachable states)
"""
from __future__ import annotations

import sys
from functools import lru_cache

sys.setrecursionlimit(1_000_000)


def moves(s: tuple[int, ...]):
    vals = sorted(set(s))
    out = set()
    for i, a in enumerate(vals):
        for b in vals[i + 1 :]:
            if (a - b) % 2 == 0:
                t = list(s)
                t.remove(a)
                t.remove(b)
                m = (a + b) // 2
                t += [m, m]
                out.add(tuple(sorted(t)))
    return out


@lru_cache(maxsize=None)
def ext(s: tuple[int, ...]) -> tuple[int, int]:
    nxt = moves(s)
    if not nxt:
        return (0, 0)
    lo = min(ext(t)[0] for t in nxt) + 1
    hi = max(ext(t)[1] for t in nxt) + 1
    return (lo, hi)


if __name__ == "__main__":
    for n in range(1, int(sys.argv[1]) + 1):
        ext.cache_clear()
        lo, hi = ext(tuple(range(1, n + 1)))
        print(n, lo, hi, ext.cache_info().currsize, flush=True)
