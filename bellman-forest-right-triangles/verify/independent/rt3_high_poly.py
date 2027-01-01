"""Claude: exact polynomial certificate for tight intervals of the high.md middle case (own method, not Codex's Bernstein).
On a near.json rectangle with bilinear masses, the test E|S| < M is equivalent (M >= 0) to
    G = (9 + k^2) k^2 Mlo^2 - 9 |k S|^2 > 0,   Mlo = p + h + (u + W)(1 + f f0) c0 <= M,
where c0 <= 1/sqrt(1 + f0^2) is rational (tangent line of sqrt(1+f^2) at f0, Cauchy-Schwarz) and k S is polynomial.
G is a polynomial in (lam, mu) with rational coefficients. On a sub-box it is re-centred exactly (Fractions) and
bounded below by h00 - sum |h_ab|."""

from fractions import Fraction as Fr
from functools import cache

import sympy as sp
from mpmath import mp, mpf
from mpmath import sqrt as msqrt

import json

NJ = json.load(open('../certificates/RT3/near.json'))


def corner(kk: int, ff: int):
    return NJ.get(f'{kk},{ff}')

lam, mu = sp.symbols("lam mu")


def c0_of(f0: Fr) -> Fr:
    with mp.workdps(50):
        v = 1 / msqrt(1 + (mpf(f0.numerator) / f0.denominator) ** 2)
        c = Fr(int(v * 10**40), 10**40)
    assert c * c * (1 + f0 * f0) <= 1
    return c


@cache
def poly(K0: int, F0: int, a: int, b: int, side: str, i: int, j: int):
    V = [[corner(K0 + ii * a, F0 + jj * b) for jj in range(2)] for ii in range(2)]
    ms = [
        sp.Integer(V[0][0][n])
        + lam * (V[1][0][n] - V[0][0][n])
        + mu * (V[0][1][n] - V[0][0][n])
        + lam * mu * (V[1][1][n] - V[1][0][n] - V[0][1][n] + V[0][0][n])
        for n in range(6)
    ]
    p, w, z, u, T, h = ms
    k = (K0 + lam * a) / sp.Integer(10**6)
    f = (F0 + mu * b) / sp.Integer(10**6)
    W = w + z
    R = 1 / k + k
    A = (R * f, R)
    B = (1 + k * f, f - k)
    C = (1 - f / k, -1 / k - f)
    sc = lambda m, v: (m * v[0], m * v[1])
    L = [
        sc(w, A),
        sc(z, A),
        sc(h, (1, 1 / k)),
        sc(p, (1, k)),
        sc(u, B),
        sc(W, C),
        (0, -T),
    ]
    Rl = [
        sc(u, A),
        sc(p, (1, 1 / k)),
        sc(h, (1, k)),
        sc(W, B),
        sc(u, C),
        (0, T - R * (p + h)),
    ]
    lst = L if side == "L" else Rl
    S = [sum(lst[m][c] for m in range(i, j + 1)) for c in (0, 1)]
    kS = [sp.expand(sp.cancel(k * S[c])) for c in (0, 1)]
    f0 = Fr(2 * F0 + b, 2 * 10**6)
    c0 = c0_of(f0)
    Mlo = (
        p
        + h
        + (u + W)
        * (1 + f * sp.Rational(f0.numerator, f0.denominator))
        * sp.Rational(c0.numerator, c0.denominator)
    )
    G = sp.expand((9 + k**2) * k**2 * Mlo**2 - 9 * (kS[0] ** 2 + kS[1] ** 2))
    P = sp.Poly(G, lam, mu)
    for x in kS:
        sp.Poly(x, lam, mu)  # raises unless k S is polynomial in (lam, mu)
    return {m: Fr(int(sp.numer(c)), int(sp.denom(c))) for m, c in P.terms()}


def shift1(coefs: dict, var: int, c: Fr, r: Fr) -> dict:
    """substitute x_var = c + r * y (exact)."""
    from math import comb

    out = {}
    for mon, v in coefs.items():
        e = mon[var]
        for t in range(e + 1):
            m2 = list(mon)
            m2[var] = t
            m2 = tuple(m2)
            out[m2] = out.get(m2, 0) + v * comb(e, t) * c ** (e - t) * r**t
    return out


def lower_bound(K0, F0, a, b, side, i, j, l0: Fr, l1: Fr, u0: Fr, u1: Fr) -> Fr:
    g = poly(K0, F0, a, b, side, i, j)
    g = shift1(g, 0, (l0 + l1) / 2, (l1 - l0) / 2)
    g = shift1(g, 1, (u0 + u1) / 2, (u1 - u0) / 2)
    return g.get((0, 0), 0) - sum(abs(v) for m, v in g.items() if m != (0, 0))


def frac_out(x, lo: bool) -> Fr:
    """exact Fraction of an mpf, pushed outward by 1e-15 (covers decimal-to-mpf rounding of leaf edges)."""
    m, e = mpf(x).man_exp
    q = Fr(int(m)) * (Fr(2) ** e)
    return q - Fr(1, 10**15) if lo else q + Fr(1, 10**15)


def certify_interval(K0, F0, a, b, side, i, j, k0, k1, f0, f1) -> bool:
    l0 = (frac_out(k0, True) * 10**6 - K0) / a
    l1 = (frac_out(k1, False) * 10**6 - K0) / a
    u0 = (frac_out(f0, True) * 10**6 - F0) / b
    u1 = (frac_out(f1, False) * 10**6 - F0) / b
    return lower_bound(K0, F0, a, b, side, i, j, l0, l1, u0, u1) > 0
