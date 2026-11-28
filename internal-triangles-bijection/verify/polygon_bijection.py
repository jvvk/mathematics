"""Stanley, Catalan Numbers A5(b), stated on the polygon itself (no binary trees).

Polygon P with vertices 0, 1, ..., N-1 (N = n+2), root edge {0, N-1}. A triangulation is a set of triangles (a, b, c)
with a < b < c. For a sub-polygon on the consecutive vertices x, x+1, ..., y (x < y) with root edge {x, y}:

  word(x, y): walk from x to y; at each vertex z write one D if z is the MIDDLE vertex of a triangle inside the
  sub-polygon, then one U for each triangle inside it having z as its SMALLEST vertex. (Empty if y - x < 2.)

Marked internal triangle D = (d1, d2, d3). Dual path from the root edge: the triangle on {x, y} is (x, c, y); if D
lies in the sub-polygon (x, c) we step LEFT, if in (c, y) we step RIGHT. Each path triangle before the last one, p,
emits
    LEFT  step: U word(c, y) D             (the region left behind lies to the right; above the axis)
    RIGHT step: D bar(word(x, c)) U        (below the axis)
At p = (a, c, b): if D is the root triangle of (c, b) the side bit is R and the five regions are
    (a, c),  (c, y1), (y1, y),  (y, y2), (y2, b)       where D = (c, y, b), y1 = apex on {c, y}, y2 = apex on {y, b};
each emits D bar(word(.)). If D is the root triangle of (a, c), mirror the whole configuration (z -> N-1-z) and use the
R rule, with side bit L.
Claim: (T, D) -> (side bit, word) is a bijection onto {L, R} x {words with n-4 U and n+1 D}.
"""

from __future__ import annotations

import sys
from functools import lru_cache
from math import comb


@lru_cache(None)
def triangulations(i: int, j: int) -> tuple:
    if j - i < 2:
        return (frozenset(),)
    out = []
    for k in range(i + 1, j):
        for a in triangulations(i, k):
            for b in triangulations(k, j):
                out.append(a | b | {(i, k, j)})
    return tuple(out)


def bar(w: str) -> str:
    return w.translate(str.maketrans("UD", "DU"))


def word(T: frozenset, x: int, y: int) -> str:
    inside = [t for t in T if x <= t[0] and t[2] <= y]
    out = []
    for z in range(x, y + 1):
        out.append("D" * sum(1 for t in inside if t[1] == z))
        out.append("U" * sum(1 for t in inside if t[0] == z))
    return "".join(out)


def apex(T: frozenset, x: int, y: int) -> int:
    return next(t[1] for t in T if t[0] == x and t[2] == y)


def encode_right(T: frozenset, D: tuple, N: int) -> str | None:
    """Encode when D is the RIGHT region's root triangle of the last path triangle; None otherwise."""
    x, y, parts = 0, N - 1, []
    while True:
        c = apex(T, x, y)
        if (x, c, y) == D:
            return None  # D is the root triangle: not internal-with-parent (cannot happen for internal D)
        nxt_left, nxt_right = (x, c), (c, y)
        # is D the root triangle of the right region?  then (x, c, y) = p
        if D[0] == c and D[2] == y:
            yy = D[1]
            y1, y2 = apex(T, c, yy), apex(T, yy, y)
            regions = [(x, c), (c, y1), (y1, yy), (yy, y2), (y2, y)]
            return "".join(parts) + "".join("D" + bar(word(T, *r)) for r in regions)
        if D[0] == x and D[2] == c:
            return None  # D hangs on the left of p: mirror case
        if D[2] <= c:  # D inside (x, c): step LEFT
            parts.append("U" + word(T, c, y) + "D")
            x, y = nxt_left
        else:  # D inside (c, y): step RIGHT
            parts.append("D" + bar(word(T, x, c)) + "U")
            x, y = nxt_right


def encode(T: frozenset, D: tuple, N: int) -> tuple[str, str]:
    w = encode_right(T, D, N)
    if w is not None:
        return ("R", w)
    m = lambda z: N - 1 - z
    Tm = frozenset(tuple(sorted(map(m, t))) for t in T)
    Dm = tuple(sorted(map(m, D)))
    w = encode_right(Tm, Dm, N)
    assert w is not None
    return ("L", w)


def internal(D: tuple, N: int) -> bool:
    a, b, c = D
    return b - a >= 2 and c - b >= 2 and not (a == 0 and c == N - 1)


def check(nmax: int) -> None:
    for n in range(4, nmax + 1):
        N = n + 2
        imgs = []
        for T in triangulations(0, N - 1):
            for D in T:
                if internal(D, N):
                    imgs.append(encode(T, D, N))
        target = 2 * comb(2 * n - 3, n - 4)
        assert len(imgs) == target, (n, len(imgs), target)
        assert len(set(imgs)) == len(imgs), f"not injective at n={n}"
        assert all(w.count("U") == n - 4 and w.count("D") == n + 1 for _, w in imgs), n
        print(
            f"n={n}: {len(imgs)} (triangulation, internal triangle) pairs -> distinct (bit, word); "
            f"= 2*C({2 * n - 3},{n - 4}), so the map is onto"
        )


if __name__ == "__main__":
    if not __debug__:
        sys.exit("refusing to run under python -O: the checks are assertions")
    check(int(sys.argv[1]) if len(sys.argv) > 1 else 11)
