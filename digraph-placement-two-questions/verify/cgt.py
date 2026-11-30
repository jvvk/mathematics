"""Canonical forms of short partisan games (normal play), exact. Games are interned ids; canonical form by removing
dominated options and bypassing reversible ones (Siegel, CGT, Ch. II). Plus Digraph placement values by bitmask.
"""

from __future__ import annotations

import sys
from fractions import Fraction as F
from functools import cache, lru_cache

sys.setrecursionlimit(1000000)

FORMS: list[tuple[frozenset, frozenset]] = []
IDS: dict = {}


def mk(L, R) -> int:
    key = (frozenset(L), frozenset(R))
    if key not in IDS:
        IDS[key] = len(FORMS)
        FORMS.append(key)
    return IDS[key]


@cache
def leq(g: int, h: int) -> bool:
    """g <= h: no g^L >= h and no h^R <= g."""
    return not any(leq(h, gl) for gl in FORMS[g][0]) and not any(
        leq(hr, g) for hr in FORMS[h][1]
    )


def eq(g, h):
    return leq(g, h) and leq(h, g)


@cache
def canon(L: frozenset, R: frozenset) -> int:
    """canonical id of {L | R}, where L, R are sets of canonical ids."""
    L, R = set(L), set(R)
    changed = True
    while changed:
        changed = False
        g = mk(L, R)
        # bypass reversible Left options: gl with some glr <= g
        for gl in list(L):
            for glr in FORMS[gl][1]:
                if leq(glr, g):
                    L.discard(gl)
                    L |= set(FORMS[glr][0])
                    changed = True
                    break
            if changed:
                break
        if changed:
            continue
        for gr in list(R):
            for grl in FORMS[gr][0]:
                if leq(g, grl):
                    R.discard(gr)
                    R |= set(FORMS[grl][1])
                    changed = True
                    break
            if changed:
                break
        if changed:
            continue
        # remove dominated
        for a in list(L):
            if any(b != a and leq(a, b) for b in L):
                L.discard(a)
                changed = True
                break
        if changed:
            continue
        for a in list(R):
            if any(b != a and leq(b, a) for b in R):
                R.discard(a)
                changed = True
                break
    return mk(L, R)


ZERO = canon(frozenset(), frozenset())


def neg(g: int) -> int:
    L, R = FORMS[g]
    return canon(frozenset(neg(r) for r in R), frozenset(neg(l) for l in L))


@cache
def number(g: int):
    """exact value if g (canonical) is a number, else None."""
    L, R = FORMS[g]
    if not L and not R:
        return F(0)
    if len(L) > 1 or len(R) > 1:
        return None
    l = number(next(iter(L))) if L else None
    r = number(next(iter(R))) if R else None
    if (L and l is None) or (R and r is None):
        return None
    if L and R and not l < r:
        return None
    if not R:
        return F(int(l) + 1) if l >= 0 else None if l != int(l) else None
    if not L:
        return F(int(r) - 1) if r <= 0 else None
    # simplest number strictly between l and r
    if l < 0 < r:
        return F(0)
    lo, hi = l, r
    sgn = 1
    if hi <= 0:
        lo, hi, sgn = -hi, -lo, -1
    n = int(lo) + 1
    if n < hi:
        return sgn * F(n)
    d = 1
    while True:
        d *= 2
        k = int(lo * d) + 1
        if F(k, d) < hi:
            return sgn * F(k, d)


def show(g: int) -> str:
    v = number(g)
    if v is not None:
        return str(v)
    L, R = FORMS[g]
    if not L and not R:
        return "0"
    if L == R == frozenset({ZERO}):
        return "*"
    return (
        "{"
        + ",".join(sorted(show(x) for x in L))
        + "|"
        + ",".join(sorted(show(x) for x in R))
        + "}"
    )


class DP:
    """Digraph placement position: N[v] = closed out-neighbourhood bitmask, blue bitmask."""

    def __init__(self, n: int, N: list[int], blue: int):
        self.n, self.N, self.blue = n, N, blue
        self.val = lru_cache(maxsize=None)(self._val)

    def _val(self, mask: int) -> int:
        L, R = set(), set()
        m = mask
        while m:
            b = m & -m
            m ^= b
            v = b.bit_length() - 1
            (L if self.blue >> v & 1 else R).add(self.val(mask & ~self.N[v]))
        return canon(frozenset(L), frozenset(R))

    def value(self) -> int:
        return self.val((1 << self.n) - 1)
