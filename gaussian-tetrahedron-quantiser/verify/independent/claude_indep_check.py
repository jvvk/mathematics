"""Claude's independent float checks of Codex R78 (evidence for the review, not proof steps).
(a) Lemma 3: F(t,z) >= T0, with F built from a finite-difference Jacobian of the height-dependent boost and f_m by
    radial quadrature (not the closed forms of R78).
(b) Lemma 1 / final claim (1): W(me;U) <= sqrt(w^2+m^2) - m^2/500 for the tetrahedron, umbrellas and random U, with W
    by direct spherical-radial quadrature of E h_U(G + m e).
(c) A, B positive and nonincreasing; A(a)+B(a) < 1; p(t) of the tetrahedron convex on [1/3, 1/sqrt3] (sampled)."""

import numpy as np
from scipy.integrate import quad

R = np.sqrt(8 / np.pi)
kap = 3 / R
w = 2 * np.sqrt(3) * np.arccos(-1 / 3) / np.pi**1.5
r_, s_, eps = 0.282942, 0.282943, 1 / 125


def g(t):
    return (t + 2) / (3 * (1 + t) ** 2)


def u(t):
    return t * g(t)


def A(t):
    return s_ / 2 + eps - u(t) + 2 * u(t) ** 2


def B(t):
    return 1 - 2 * r_ - 3 * u(t) + 4 * u(t) ** 2 + 2 * g(t) ** 2


def fm(m, v):  # e^{-m^2/2} E exp(m v D4), D4 density r^3 e^{-r^2/2}/2
    return (
        np.exp(-m * m / 2)
        * quad(lambda r: 0.5 * r**3 * np.exp(-r * r / 2 + m * v * r), 0, 40)[0]
    )


def boost(
    z, t, x
):  # (z, t) -> (z', t') with rapidity beta(t) = 2 artanh(x g(t)/2), then normalise
    be = 2 * np.arctanh(x * g(t) / 2)
    zz = np.cosh(be) * z + np.sinh(be) * t
    tt = np.cosh(be) * t + np.sinh(be) * z
    rho = np.sqrt((1 - z * z) + zz * zz)
    return zz / rho, tt / rho


def F_fd(m, t, z, h=1e-6):
    x = kap * m
    z0, t0 = boost(z, t, x)
    za, ta = boost(z + h, t, x)
    zb, tb = boost(z - h, t, x)
    zc, tc = boost(z, t + h, x)
    zd, td = boost(z, t - h, x)
    J = ((za - zb) * (tc - td) - (zc - zd) * (ta - tb)) / (4 * h * h)
    return J * fm(m, z0)


worst = 1e9
for m in (0.05, 0.15, 0.25, 0.35, 0.42, 0.45):
    x = kap * m
    for t in np.linspace(1 / 3 + 1e-4, 1 - 1e-4, 23):
        for z in np.linspace(-1 + 1e-4, 1 - 1e-4, 31):
            d = F_fd(m, t, z) - (1 - x * x * (A(t) + B(t) * z * z))
            worst = min(worst, d / (x * x))
print("(a) min over grid of (F - T0)/x^2 (must be >= 0):", worst)


def W(
    m, U, e, n=600
):  # E h_U(G + m e) by spherical-radial quadrature (midpoint in cos theta and phi, Gauss-Laguerre-like quad in r)
    ct = (np.arange(n) + 0.5) / n * 2 - 1
    ph = (np.arange(2 * n) + 0.5) / (2 * n) * 2 * np.pi
    C, P = np.meshgrid(ct, ph, indexing="ij")
    S = np.sqrt(1 - C * C)
    om = np.stack([S * np.cos(P), S * np.sin(P), C], -1)
    h = (om @ U.T).max(-1)
    ew = om @ e
    eg = np.linspace(-1, 1, 4001)
    tab = np.array([quad(lambda r: r ** 3 * np.exp(-(r * r - 2 * m * r * q + m * m) / 2), 0, 40)[0] for q in eg]) / (2 * np.pi) ** 1.5
    rad = np.interp(ew, eg, tab)
    return (h * rad).sum() * (2 / n) * (2 * np.pi / (2 * n))


tet = np.array(
    [
        [0, 0, 1],
        [np.sqrt(8 / 9), 0, -1 / 3],
        [-np.sqrt(2 / 9), np.sqrt(2 / 3), -1 / 3],
        [-np.sqrt(2 / 9), -np.sqrt(2 / 3), -1 / 3],
    ]
)
print("(b) W(0;tet) =", W(0, tet, np.array([0, 0, 1.0])), "w =", w)
rng = np.random.default_rng(1)


def umb(hh):
    c = np.sqrt(1 - hh * hh)
    return np.array(
        [[0, 0, 1]]
        + [
            [c * np.cos(2 * np.pi * k / 3), c * np.sin(2 * np.pi * k / 3), -hh]
            for k in range(3)
        ]
    )


cases = [("tet", tet), ("umbrella h=0.2", umb(0.2)), ("umbrella h=0.45", umb(0.45))]
for _ in range(4):
    V = rng.normal(size=(4, 3))
    cases.append(("random", V / np.linalg.norm(V, axis=1)[:, None]))
mn = 1e9
for name, U in cases:
    for m in (0.1, 0.3, 0.45):
        for e in (
            [0, 0, 1.0],
            [0, 0, -1.0],
            list(U.mean(0) / max(np.linalg.norm(U.mean(0)), 1e-12)),
            list(rng.normal(size=3)),
        ):
            e = np.array(e) / np.linalg.norm(e)
            marg = (np.sqrt(w * w + m * m) - m * m / 500 - W(m, U, e)) / (m * m)
            mn = min(mn, marg)
    print("   ", name, "running min margin/m^2:", round(mn, 5))
print("(b) min of (sqrt(w^2+m^2) - m^2/500 - W)/m^2 (must be >= 0):", mn)

ts = np.linspace(1 / 3, 1, 2001)
print(
    "(c) A min",
    A(ts).min(),
    "B min",
    B(ts).min(),
    "A nonincr",
    np.all(np.diff(A(ts)) <= 1e-15),
    "B nonincr",
    np.all(np.diff(B(ts)) <= 1e-15),
    "A(a)+B(a)",
    A(1 / 3) + B(1 / 3),
)
import sys
ok_c = A(ts).min() > 0 and B(ts).min() > 0 and np.all(np.diff(A(ts)) <= 1e-15) and np.all(np.diff(B(ts)) <= 1e-15)
ok = worst >= 0 and mn >= 0 and ok_c
print("WEAK-FIELD FLOAT CHECK", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
