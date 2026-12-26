"""Numerical check of Figure 1 (d = 2): the four drawn curves are precisely 1-intersecting with touching graph Q_2.

Reads the cubic Bezier segments of figure_d2_bezier.json (the same coordinates as the TikZ figure), samples
each curve densely and checks for every pair: (1) away from the marked meeting point the curves stay apart and
never cross; (2) at the marked point the curves cross (labels at Hamming distance 2) or stay on one side of each
other (distance 1). Also checks the counterclockwise order 00,01,10,11 of the starting points and that no curve
enters the ground disc of radius 0.25.
"""
from __future__ import annotations

import json
import math
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
BEZ = json.load(open(HERE / "figure_d2_bezier.json"))
MEET = {("00", "11"): (0, 0.75), ("01", "10"): (0, -0.8), ("00", "01"): (2.2, 0), ("00", "10"): (1.9, -1.6),
        ("01", "11"): (-2.2, 0), ("10", "11"): (-1.9, -1.6)}
R0 = 0.25


def sample(segs, n=1500):
    pts = []
    for P0, P1, P2, P3 in segs:
        for s in range(n):
            t = s / n
            pts.append(tuple((1 - t) ** 3 * a + 3 * (1 - t) ** 2 * t * b + 3 * (1 - t) * t ** 2 * c + t ** 3 * e
                             for a, b, c, e in zip(P0, P1, P2, P3)))
    pts.append(tuple(segs[-1][3]))
    return pts


def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def proper_crossings(P, Q):
    hits = []
    for a in range(len(P) - 1):
        p0, p1 = P[a], P[a + 1]
        lox, hix = min(p0[0], p1[0]), max(p0[0], p1[0])
        loy, hiy = min(p0[1], p1[1]), max(p0[1], p1[1])
        for b in range(len(Q) - 1):
            q0, q1 = Q[b], Q[b + 1]
            if max(q0[0], q1[0]) < lox or min(q0[0], q1[0]) > hix or max(q0[1], q1[1]) < loy or min(q0[1], q1[1]) > hiy:
                continue
            if cross(p0, p1, q0) * cross(p0, p1, q1) < 0 and cross(q0, q1, p0) * cross(q0, q1, p1) < 0:
                hits.append(p0)
    return hits


def side(P, x):
    """Sign of point x relative to the sampled curve P at its nearest point."""
    k = min(range(len(P) - 1), key=lambda i: math.dist(P[i], x))
    return math.copysign(1, cross(P[k], P[k + 1], x))


S = {k: sample(v) for k, v in BEZ.items()}
for (a, b), M in MEET.items():
    P, Q = S[a], S[b]
    far = min(math.dist(p, q) for p in P[::3] if math.dist(p, M) > 0.12 for q in Q[::3])
    extra = [h for h in proper_crossings(P, Q) if math.dist(h, M) > 0.02]
    assert far > 0.03 and not extra, (a, b, far, extra)
    k = min(range(len(Q)), key=lambda i: math.dist(Q[i], M))
    before, after = Q[max(k - 40, 0)], Q[min(k + 40, len(Q) - 1)]
    crosses = side(P, before) != side(P, after)
    hamming = sum(x != y for x, y in zip(a, b))
    assert crosses == (hamming == 2), (a, b, crosses)
    print(f"{a}-{b}: meet once at {M}, {'cross' if crosses else 'touch'}; elsewhere at least {far:.3f} apart")
ang = {k: math.atan2(P[0][1], P[0][0]) % (2 * math.pi) for k, P in S.items()}
start = ang["00"]
assert sorted(S, key=lambda k: (ang[k] - start) % (2 * math.pi)) == ["00", "01", "10", "11"]
assert all(math.hypot(*p) >= R0 - 1e-9 for P in S.values() for p in P)
print("starting points counterclockwise 00,01,10,11; no curve enters the ground disc; figure OK")
