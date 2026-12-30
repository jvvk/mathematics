"""Independent exact check of the eight-star fractional design (paper, Proposition 9). Own code; the only input is
the operator table of the report (images of the basis vectors 1, 2, 4, ..., 64 under a lift of J at each centre)."""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations

if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")

OPS = {
    1: [0, 4, 6, 16, 24, 64, 96],
    2: [4, 0, 5, 32, 72, 40, 120],
    8: [16, 32, 67, 0, 17, 34, 119],
    11: [20, 36, 69, 48, 80, 99, 16],
    52: [94, 83, 20, 68, 4, 16, 88],
    55: [90, 84, 17, 72, 79, 80, 8],
    61: [78, 65, 94, 93, 21, 88, 13],
    62: [74, 69, 91, 88, 94, 24, 86],
}


def apply(cols: list[int], v: int) -> int:
    r = 0
    for i in range(7):
        if v >> i & 1:
            r ^= cols[i]
    return r


def span(*gens: int) -> frozenset[int]:
    s = {0}
    for g in gens:
        s |= {x ^ g for x in s}
    return frozenset(s - {0})


lines = {span(a, b) for a, b in combinations(range(1, 128), 2)}
planes = {span(a, b, c) for a, b, c in combinations(range(1, 128), 3)}
planes = {p for p in planes if len(p) == 7}
assert len(lines) == 2667 and len(planes) == 11811
lines_of = {p: [l for l in lines if l <= p] for p in planes}
assert all(len(v) == 7 for v in lines_of.values())

D = span(3, 9, 53)
assert len(D) == 7 and set(OPS) == {1 ^ d for d in D} | {1}  # centres = affine space 1 + D

prescribed: set[frozenset[int]] = set()
for c, cols in OPS.items():
    for x in range(1, 128):
        jx = apply(cols, x)
        assert apply(cols, jx) ^ jx ^ x in (0, c)  # J^2 + J + 1 = 0 on V/<c>
    star = {span(c, x, apply(cols, x)) for x in range(1, 128) if x != c}
    assert len(star) == 21 and all(len(p) == 7 and c in p for p in star)
    # the 21 planes partition the 63 points of V/<c>: each line through c lies in exactly one of them
    assert sorted(len([p for p in star if l <= p]) for l in lines if c in l) == [1] * 63
    prescribed |= star

ones = prescribed | {D}
assert len(ones) == 141
covered = [l for p in ones for l in lines_of[p]]
assert len(covered) == len(set(covered)) == 7 * 141  # the weight-one planes share no line
cov = set(covered)
resid = lines - cov
avail = [p for p in planes if all(l in resid for l in lines_of[p])]
deg = {l: 0 for l in resid}
for p in avail:
    for l in lines_of[p]:
        deg[l] += 1
w = {p: Fraction(1) for p in ones}
for p in avail:
    w[p] = Fraction(1, 6) if any(deg[l] == 6 for l in lines_of[p]) else Fraction(1, 3)
total = {l: Fraction(0) for l in lines}
for p, x in w.items():
    for l in lines_of[p]:
        total[l] += x
assert all(t == 1 for t in total.values())
nd = sorted({d for d in deg.values()})
print(f"PASS: 8 Desarguesian stars, 141 weight-one planes, {len(avail)} available planes, residual degrees {nd}, "
      f"{sum(1 for d in deg.values() if d == 4)} lines of degree 4 and {sum(1 for d in deg.values() if d == 6)} of degree 6; "
      f"all 2667 line sums equal 1")
