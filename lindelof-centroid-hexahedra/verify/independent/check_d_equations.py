"""Independent check of the type 3^3 4^2 5 conditions (1)-(4) of the paper (Claude, 2026-12-30).

Our own construction: the plane through U+, M, N (solved directly), the condition that W+ lies on it and that it is
tangent; the quadrilateral U+ W+ N M centroid computed from a fan with signed areas. Compared with the paper's
closed forms P, T, Y and B. Exits non-zero on any failure.

  A. At >= 90 random (v, y), solve OUR planarity + tangency for (t, l); the paper's P and T must vanish there.
  B. Along curves on that surface, at every root of OUR cleared Y-centroid residual, the paper's Y must vanish.
  C. The shoelace first moment in X of the pentagon equals v^2 a B / 3.
Run: python3 check_d_equations.py   (mpmath only; ~2 minutes)
"""

import random
import sys

import mpmath as mp

mp.mp.dps = 40
FAIL = []


def fail(msg: str) -> None:
    FAIL.append(msg)
    print("FAIL:", msg)


def tri(v, t, y):
    x = v * v
    h = (5 + t) * x / (1 + x)
    m = h / x - 1 - t
    k = 6 * y * y * x / (1 + y * y * x)
    n = 2 * y - k / (x * y)
    a = mp.sqrt((1 - t) * h)
    return x, h, m, k, n, a


def cross(p, q):
    return mp.matrix(
        [
            p[1] * q[2] - p[2] * q[1],
            p[2] * q[0] - p[0] * q[2],
            p[0] * q[1] - p[1] * q[0],
        ]
    )


def ours(v, t, y, l):
    """(W+ off the plane through U+,M,N; |g|^2-1; cleared centroid-minus-contact vector)."""
    x, h, m, k, n, a = tri(v, t, y)
    O = mp.matrix([0, 0, 1])
    U = mp.matrix([t * v, a, 0])
    W = mp.matrix([-y * v, l * a, 0])
    M = mp.matrix([m * v, 0, h])
    N = mp.matrix([n * v, 0, k])
    A = mp.matrix([[*(N - O)], [*(M - O)], [*(U - O)]])
    g = mp.lu_solve(A, mp.matrix([1, 1, 1]))  # plane g.(X-O)=1 through N, M, U+
    plan = mp.fdot(g, W - O) - 1
    tan = mp.fdot(g, g) - 1
    A1 = mp.fdot(cross(W - U, N - U), g)
    A2 = mp.fdot(cross(N - U, M - U), g)
    contact = O + g / mp.fdot(g, g)
    cleared = (A1 * (U + W + N) + A2 * (U + N + M)) / 3 - (A1 + A2) * contact
    return plan, tan, cleared


def paper(v, t, y, l):
    x, h, m, k, n, a = tri(v, t, y)
    p, q, D = l - 1, t + y, t * l + y
    r = (D - p * m) / h
    P = p * n + r * k - D
    T = p**2 / x + q**2 / ((1 - t) * h) + 2 * r * D - D**2
    A1 = (t + y) * k
    A2 = (t - n) * h + (m - t) * k
    Y = (A1 * (1 + l) + A2) * (1 - t) * h * (D - r) - 3 * (A1 + A2) * q
    return P, T, Y


def surface(v, y, guess):
    r = mp.findroot(lambda tt, ll: list(ours(v, tt, y, ll)[:2]), guess)
    if abs(mp.im(r[0])) + abs(mp.im(r[1])) > mp.mpf(10) ** -30:
        raise ValueError("complex")
    return mp.re(r[0]), mp.re(r[1])


def admissible(v, t, y, l):
    x, h, *_ = tri(v, t, y)
    return -y < t < 1 and l > 0 and h > 0


# A
random.seed(1)
nA, worst = 0, mp.mpf(0)
for _ in range(400):
    v = mp.mpf(random.uniform(0.4, 3))
    y = mp.mpf(random.uniform(0.52, 1.6))
    try:
        t, l = surface(
            v, y, (mp.mpf(random.uniform(-0.4, 0.9)), mp.mpf(random.uniform(0.2, 2.5)))
        )
    except (ValueError, ZeroDivisionError):
        continue
    if not admissible(v, t, y, l):
        continue
    P, T, _ = paper(v, t, y, l)
    worst = max(worst, abs(P), abs(T))
    nA += 1
print(
    f"A: {nA} points on our planarity+tangency surface; max |P|,|T| = {mp.nstr(worst, 3)}"
)
if nA < 90:
    fail(f"A: only {nA} points")
if worst > mp.mpf(10) ** -30:
    fail("A: P or T does not vanish")

# B
random.seed(7)
nB, worstY = 0, mp.mpf(0)
for _ in range(25):
    v = mp.mpf(random.uniform(0.5, 3))
    g = None
    for _ in range(40):
        try:
            g = surface(
                v,
                mp.mpf("0.55"),
                (mp.mpf(random.uniform(-0.4, 0.9)), mp.mpf(random.uniform(0.2, 2.5))),
            )
            if admissible(v, g[0], mp.mpf("0.55"), g[1]):
                break
            g = None
        except (ValueError, ZeroDivisionError):
            g = None
    if g is None:
        continue
    prev = None
    for i in range(106):
        y = mp.mpf("0.55") + i * mp.mpf("0.01")
        try:
            g = surface(v, y, g)
        except (ValueError, ZeroDivisionError):
            prev = None
            continue
        if not admissible(v, g[0], y, g[1]):
            prev = None
            continue
        cy = ours(v, g[0], y, g[1])[2][1]
        if prev is not None and prev[2] * cy < 0:
            lo, hi, glo = prev[0], y, prev[1]
            try:
                for _ in range(90):
                    mid = (lo + hi) / 2
                    gm = surface(v, mid, glo)
                    if ours(v, gm[0], mid, gm[1])[2][1] * prev[2] > 0:
                        lo, glo = mid, gm
                    else:
                        hi = mid
                gm = surface(v, lo, glo)
            except (ValueError, ZeroDivisionError):
                prev = (y, g, cy)
                continue
            Yv = paper(v, gm[0], lo, gm[1])[2]
            worstY = max(worstY, abs(Yv))
            nB += 1
        prev = (y, g, cy)
print(f"B: {nB} roots of our Y-centroid residual; max |Y| there = {mp.nstr(worstY, 3)}")
if nB < 3:
    fail(f"B: only {nB} roots")
if worstY > mp.mpf(10) ** -20:
    fail("B: Y does not vanish at a root of our Y-centroid residual")

# C
random.seed(3)
worstB = 0.0
for _ in range(50):
    v, a = random.uniform(0.5, 3), random.uniform(0.3, 2)
    t, y, l = (
        random.uniform(-0.4, 0.9),
        random.uniform(0.5, 1.5),
        random.uniform(0.2, 2.5),
    )
    pts = [(v, 0), (t * v, a), (-y * v, l * a), (-y * v, -l * a), (t * v, -a)]
    moment = (
        sum(
            (pts[i][0] + pts[(i + 1) % 5][0])
            * (pts[i][0] * pts[(i + 1) % 5][1] - pts[(i + 1) % 5][0] * pts[i][1])
            for i in range(5)
        )
        / 6
    )  # = area * centroid_X
    B = (1 - t) * (1 + 2 * t) + (t + y) * (2 * t - y + l * (t - 2 * y))
    worstB = max(worstB, abs(moment - v * v * a * B / 3))
print(f"C: 50 pentagons; max |moment - v^2 a B/3| = {worstB:.2e}")
if worstB > 1e-9:
    fail("C: pentagon moment")

if FAIL:
    sys.exit(1)
print("OK")
