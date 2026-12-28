"""Independent numerical and exact checks for 'Covering the plane by thin annuli'.

Shares no code with the Lean proof. Run: python3 check.py   (numpy; about 20 seconds)

1. Coverage of the segment system at b = 1/22 on a fine grid over one period. A point p is at distance
   exactly 1 from a segment s iff dmin(p, s) <= 1 <= dmax(p, s), so the slack
   max over segments of min(1 - dmin, dmax - 1) must be >= 0 everywhere. A grid cannot prove coverage
   (the Lean proof does); it checks that the system as written in the paper has no visible gap.
2. Mutant: columns 0.3% wider. The same grid procedure (the grid scales with X) must find a gap (negative slack).
3. Closed forms at b = 1/22 and the comparison with the conjectured value.
4. The rational inequality ending the lower bound, in exact arithmetic.
"""

from fractions import Fraction as Fr
from math import factorial, isclose, pi, sqrt

import sys

import numpy as np


def require(ok: bool, msg: str) -> None:
    """Fail loudly; unlike assert, this cannot be switched off with python -O."""
    if not ok:
        print("FAILED:", msg)
        sys.exit(1)


def system(
    b: float, widen: float = 1.0
) -> tuple[float, float, list[tuple[float, float, float, float]]]:
    f = lambda t: sqrt(1 - t * t)
    g = lambda t: sqrt(2 * t - t * t)
    a = 1 + f(b)
    X = (2 + f(b) + g(b)) * widen
    segs = []
    for j in range(-2, 4):
        for k in range(-4, 5):
            y = j + 2 * k
            segs.append((j * X - 1, y, j * X + 1, y))
        for k in range(-3, 3):
            y = j + 4 * k + 1
            for s in (1, -1):
                segs.append((j * X + s * a, y - b, j * X + s * a, y + b))
    return X, a, segs


def slack(px: np.ndarray, py: np.ndarray, segs) -> np.ndarray:
    best = np.full(px.shape, -np.inf)
    for x0, y0, x1, y1 in segs:
        dx, dy = x1 - x0, y1 - y0
        L2 = dx * dx + dy * dy
        t = np.clip(((px - x0) * dx + (py - y0) * dy) / L2, 0, 1)
        dmin = np.hypot(px - (x0 + t * dx), py - (y0 + t * dy))
        dmax = np.maximum(np.hypot(px - x0, py - y0), np.hypot(px - x1, py - y1))
        best = np.maximum(best, np.minimum(1 - dmin, dmax - 1))
    return best


def grid_min_slack(b: float, widen: float, n: int = 1200) -> float:
    X, _, segs = system(b, widen)
    # one period: x in [0, X], y in [0, 4]
    xs = np.linspace(0, X, n)
    ys = np.linspace(0, 4, int(n * 4 / X))
    px, py = np.meshgrid(xs, ys)
    return float(slack(px, py, segs).min())


b = 1 / 22
m = grid_min_slack(b, 1.0)
print(f"1. b = 1/22, min slack over one period: {m:.3e}")
require(m >= -1e-9, "gap found in the paper's system")

m_mut = grid_min_slack(b, 1.003)
print(f"2. mutant (columns 0.3% wider), min slack: {m_mut:.3e}")
require(m_mut < -1e-4, "mutant not caught: the grid is too coarse to see gaps")

X, a, _ = system(b)
dens = 2 * pi * (1 + b) / X
closed = 46 * pi / (44 + sqrt(483) + sqrt(43))
conj = pi * sqrt(51 * sqrt(17) - 107) / 16
print(
    f"3. density 2pi(1+b)/X = {dens:.10f}; closed form {closed:.10f}; conjectured {conj:.10f}"
)
require(isclose(dens, closed, rel_tol=1e-14) and closed < conj - 0.003, "check failed")
require(abs(closed - 1.9923328153) < 1e-9 and abs(conj - 1.9954213429) < 1e-9, "check failed")

e, d = Fr(1, 10**4), Fr(1, 100)
s = 1 - e
C = Fr(5, 3) + 2 * ((1 + e) ** 2 - 1) + 2 * e * (1 + e) ** 2
L = (2 + 2 * e) * (2 + e) ** 2
v = (C + L * d) / s**4 - 1
x = Fr(37, 8)
exp_partial = sum(x**k / factorial(k) for k in range(13))  # a lower bound for e^(37/8)
lhs = 1 - Fr(2, 100) * (
    2 + x
)  # lower bound for 1 - 0.02(2 + log 100) since log 100 < 37/8
print(f"4. <p^2> - 1 <= {v} = {float(v):.10f}; exp(37/8) > {float(exp_partial):.4f}")
require(v == Fr(22430480030180597, 29988001799880003) and v < Fr(3, 4), "check failed")
require(exp_partial > 100 and lhs >= Fr(347, 400) and Fr(347, 400) ** 2 > Fr(3, 4), "check failed")
print("ALL CHECKS PASSED")
