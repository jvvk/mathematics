"""Independent check: total internal triangles over all triangulations of the (n+2)-gon = 2*binom(2n-3, n-4)."""
import sys
from functools import lru_cache
from math import comb
if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")
@lru_cache(None)
def tri(i, j):
    """All triangulations of the polygon on vertices i..j (as frozensets of triangles)."""
    if j - i < 2:
        return (frozenset(),)
    out = []
    for k in range(i + 1, j):
        for a in tri(i, k):
            for b in tri(k, j):
                out.append(a | b | {(i, k, j)})
    return tuple(out)
for n in range(3, 12):
    N = n + 2
    edges = {frozenset((v, (v + 1) % N)) for v in range(N)}
    total = sum(1 for T in tri(0, N - 1) for (a, b, c) in T
                if not ({frozenset((a, b)), frozenset((b, c)), frozenset((a, c))} & edges))
    expect = 2 * comb(2 * n - 3, n - 4) if n >= 4 else 0
    assert total == expect, (n, total, expect)
    print(f"n={n}: {total} internal triangles over {len(tri(0, N - 1))} triangulations = 2*C({2*n-3},{n-4})")
