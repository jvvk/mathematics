"""Independent recheck of the proof (shares no code with certificate.py or modular.gp).

What it asserts, and how (exact, to finite order, or numerically):
  1. P and Q annihilate G (Lemma 2.1): exact, coefficientwise for j, l < 30.
  2. Each curve of Table 1 meets Sun's point exactly at z0: exact.
  3. Identities (A) and (B) of Proposition 3.1: exact rational coefficients of g and h computed from the double
     series, to order z^30, with b rebuilt from its Schwarzian definition (9). A finite-order test, not a proof.
  4. Lemmas 5.1 and 5.3 numerically: T fixes tau0, R(T tau) agrees with the fifth column of Table 2 at two test
     points, R(tau0) = X(z0) = the listed value in its range; (C) at z0 equals Sun's ordered sum
     sum C(2n,n) F_n(x) t^n, and alpha h + beta g equals the right side of each identity, to 1e-25.
  5. Segment conditions of Section 3 and monotonicity of X: sampled at 400 points (the paper proves them by hand).
  6. The bounds |q0| < rho and B_M of Lemma 5.3: numerical.
The exact root counts of Lemma 5.3 are in recheck_modular.gp.
Run: python3 recheck.py   (about 2 minutes).  Prints PASS lines; any failure raises AssertionError.
"""

from fractions import Fraction as Fr
from math import comb
from math import factorial as fa

import sympy as S
if not __debug__:
    raise SystemExit("run without -O: every check here is an assert statement")
from mpmath import (
    cbrt,
    diff,
    exp,
    fabs,
    im,
    mp,
    mpc,
    mpf,
    pi,
    polyroots,
    qp,
    sqrt,
)

# ---------------------------------------------------------------- the paper's data (Table 1, Table 2, Theorem 1.1)
z = S.symbols("z")
A2, B2 = 5 * z**2 - 8 * z + 4, 17 * z**2 - 12 * z + 4
A1, B1, C1 = z**2 - 8 * z + 8, z**2 + 2 * z - 4, (z**2 + 8) * (9 * z**2 - 16 * z + 8)
CURVE34 = dict(
    U=4 * z * (1 - 3 * z) / (1 - 4 * z),
    V=4 * z**4 / (1 - 4 * z),
    X=1 / z,
    M=30,
    m0=1,
    w2=(1 + z) * (1 - 3 * z) * (1 - 8 * z),
    J=6 * z * (z - 1) * (4 * z - 1) / (5 * (18 * z**2 - 8 * z + 1)),
    F=2 * (z + 1) * (3 * z - 1) * (4 * z - 1) / (5 * (18 * z**2 - 8 * z + 1)),
)
CASES = {
    1: dict(
        U=-z * (3 * z - 4) * (z**2 + 4 * z - 8) ** 2 / (2 * (z + 2) * A1**2),
        V=z**4 * B1**3 / (8 * (z + 2) ** 3 * A1**2),
        X=(4 / z - 1) ** 2 - 1,
        M=30,
        m0=2,
        w2=-(B1**2) * (3 * z - 4) * (z + 4) * (z - 1) * (z - 2) / (4 * (z + 2) * A1**2),
        J=-3 * z * (z - 4) * (z - 2) * (z**2 + 8 * z - 8) / (10 * C1),
        F=-(z + 2) * (z + 4) * (3 * z - 4) * A1 / (10 * C1),
        z0poly=3 * z**2 + 8 * z - 8,
        iv=(S.Rational(3, 4), S.Rational(4, 5)),
        x=-324,
        t=S.Rational(-1, 1728),
        ab=(6, 1),
        tau="i/sqrt6",
        R0=lambda: 10 + 2 * sqrt(10),
        rng=lambda r: r > 12,
        rhs=lambda: 24 / (25 * pi) * sqrt(375 + 120 * sqrt(10)),
    ),
    2: dict(
        U=z * A2 / (3 * z - 2) ** 2,
        V=z**2 * (z - 1) ** 3 / (3 * z - 2) ** 2,
        X=16 * (1 / z - 1) ** 2,
        M=10,
        m0=2,
        w2=(1 - z) ** 2 * (1 - 2 * z) * A2 / (2 - 3 * z) ** 2,
        J=-z * (5 * z - 2) * (7 * z**2 - 16 * z + 8) / (20 * (z - 1) ** 2 * B2),
        F=3 * (3 * z - 2) * A2 / (10 * (z - 1) * B2),
        z0poly=10 * z**3 - 25 * z**2 + 20 * z - 4,
        iv=(S.Rational(29, 100), S.Rational(3, 10)),
        x=-20,
        t=S.Rational(-1, 160),
        ab=(4, 1),
        tau="i/sqrt2",
        R0=lambda: max(
            r.real for r in polyroots([1, -88, -112, -256]) if fabs(im(r)) < 1e-30
        ),
        rng=lambda r: r > 80,
        rhs=lambda: (
            sqrt(30)
            / (5 * pi)
            * (5 + cbrt(145 + 30 * sqrt(6)))
            / (145 + 30 * sqrt(6)) ** (mpf(1) / 6)
        ),
    ),
    3: dict(
        **CURVE34,
        z0poly=6 * z + 1,
        iv=(-1, 0),
        x=-324,
        t=S.Rational(1, 2160),
        ab=(357, 103),
        tau="1/2+i sqrt(7/60)",
        R0=lambda: mpf(-6),
        rng=lambda r: r < -4,
        rhs=lambda: 90 / pi,
    ),
    4: dict(
        **CURVE34,
        z0poly=9 * z - 1,
        iv=(0, 1),
        x=486,
        t=S.Rational(1, 3645),
        ab=(1, 0),
        tau="i/sqrt15",
        R0=lambda: mpf(9),
        rng=lambda r: r > 4,
        rhs=lambda: 10 / (3 * pi),
    ),
}
SCHW = {
    30: (
        lambda X: X * (X - 8) * (X - 4) * (X - 3) * (X + 1),
        lambda X: (
            X**8
            - 22 * X**7
            + 225 * X**6
            - 1292 * X**5
            + 4436 * X**4
            - 8304 * X**3
            + 5124 * X**2
            + 2016 * X
            + 6912
        ),
    ),
    10: (
        lambda X: X * (X - 16) * (X + 4),
        lambda X: X**4 - 16 * X**3 + 224 * X**2 + 976 * X + 3840,
    ),
}


# ---------------------------------------------------------------- 1. PDEs
def a(j, l):
    if j < 0 or l < 0:
        return Fr(0)
    n = j + l
    return Fr(fa(j + 3 * l), fa(j) * fa(l) ** 3) * Fr(comb(2 * n, n), 4**n)


def check_pde(nmax=30):
    for j in range(nmax):
        for l in range(nmax):
            p = j * (j + l) * a(j, l) - (j + l - Fr(1, 2)) * (j + 3 * l) * a(j - 1, l)
            q = (
                2 * l * (l + j - 2 + Fr(1, 2)) * a(j - 2, l)
                + 2 * l * (2 * l - (j - 1)) * a(j - 1, l)
                - 12 * j * (j + 3 * (l - 1) + 1) * a(j, l - 1)
            )
            assert p == 0 and q == 0, (j, l)
    print("PASS 1: P and Q annihilate G (j, l <", nmax, ")")


# ---------------------------------------------------------------- 2. curves meet Sun's points
def z0_root(d):
    roots = [
        r for r in S.Poly(d["z0poly"], z).real_roots() if d["iv"][0] < r < d["iv"][1]
    ]
    assert len(roots) == 1
    return roots[0]


def check_points():
    for c, d in CASES.items():
        r = z0_root(d)
        assert S.simplify((d["U"] / d["V"]).subs(z, r) - d["x"]) == 0, c
        assert S.simplify((d["V"] / 4).subs(z, r) - d["t"]) == 0, c
    print("PASS 2: each curve meets (x, t) at z0")


# ---------------------------------------------------------------- 3. (A), (B) on series
def check_AB(N=30):
    def ser(expr):
        s = S.series(expr, z, 0, N).removeO()
        P = S.Poly(s, z)
        return [
            Fr(int(S.fraction(c)[0]), int(S.fraction(c)[1]))
            for c in (P.coeff_monomial(z**i) for i in range(N))
        ]

    def mul(A, B):
        C = [Fr(0)] * N
        for i, x in enumerate(A):
            if x:
                for j in range(N - i):
                    C[i + j] += x * B[j]
        return C

    for c, d in CASES.items():
        if c == 4:
            continue  # same curve as case 3
        Us, Vs = ser(d["U"]), ser(d["V"])
        ou = next(i for i, x in enumerate(Us) if x)
        ov = next(i for i, x in enumerate(Vs) if x)
        Up = [[Fr(1)] + [Fr(0)] * (N - 1)]
        while len(Up) * ou < N:
            Up.append(mul(Up[-1], Us))
        Vp = [[Fr(1)] + [Fr(0)] * (N - 1)]
        while len(Vp) * ov < N:
            Vp.append(mul(Vp[-1], Vs))
        g = [Fr(0)] * N
        h = [Fr(0)] * N
        for j in range(len(Up)):
            for l in range(len(Vp)):
                if j * ou + l * ov >= N:
                    continue
                T = mul(Up[j], Vp[l])
                for i in range(N):
                    g[i] += a(j, l) * T[i]
                    h[i] += (j + l) * a(j, l) * T[i]
        L = lambda s: [i * x for i, x in enumerate(s)]
        Jn, Jd = S.fraction(S.together(d["J"]))
        Fn, Fd = S.fraction(S.together(d["F"]))
        res = [
            x - y - w
            for x, y, w in zip(
                mul(ser(Jd * Fd), h), mul(ser(Jn * Fd), g), mul(ser(Fn * Jd), L(g))
            )
        ]
        assert all(x == 0 for x in res), ("A", c)
        H, Nm = SCHW[d["M"]]
        X = d["X"]
        Xp = S.diff(X, z)
        schw = S.diff(X, z, 3) / Xp - S.Rational(3, 2) * (S.diff(X, z, 2) / Xp) ** 2
        p = S.cancel(z * S.diff(d["w2"], z) / (2 * d["w2"]))
        Lp = S.cancel(z * S.diff(p, z))
        b = S.cancel(
            (
                z**2 * (Nm(X) / (2 * H(X) ** 2) * Xp**2 + schw)
                - S.Rational(1, 2)
                + Lp
                + p**2 / 2
            )
            / 2
        )
        assert S.limit(p, z, 0) == 0 and S.limit(b, z, 0) == 0
        Lb = S.cancel(z * S.diff(b, z))
        cs = [2 * Lb + 4 * p * b, Lp + 2 * p**2 + 4 * b, 3 * p]
        den = S.lcm_list([S.fraction(S.together(e))[1] for e in cs])
        Lg = L(g)
        L2g = L(Lg)
        L3g = L(L2g)
        res = [
            sum(t)
            for t in zip(
                mul(ser(den), L3g),
                mul(ser(S.cancel(den * cs[2])), L2g),
                mul(ser(S.cancel(den * cs[1])), Lg),
                mul(ser(S.cancel(den * cs[0])), g),
            )
        ]
        assert all(x == 0 for x in res), ("B", c)
    print("PASS 3: (A) and (B) on all three curves to order", N)


# ---------------------------------------------------------------- 4-6. numerics
mp.dps = 40


def eta(t):
    return exp(2j * pi * t / 24) * qp(exp(2j * pi * t))


def E(M, t):
    if M == 30:
        return (
            eta(3 * t)
            * eta(5 * t)
            * eta(6 * t)
            * eta(10 * t)
            / (eta(t) * eta(2 * t) * eta(15 * t) * eta(30 * t))
        )
    return (eta(t) * eta(2 * t) / (eta(5 * t) * eta(10 * t))) ** 2


def R(M, t):
    e = E(M, t)
    return 2 + e + 1 / e if M == 30 else 6 + e + 25 / e


TAU = {
    1: (1j / sqrt(6), lambda t: -1 / (6 * t), lambda t: R(30, t / 5)),
    2: (1j / sqrt(2), lambda t: -1 / (2 * t), lambda t: R(10, t / 5)),
    3: (
        mpf(1) / 2 + 1j * sqrt(mpf(7) / 60),
        lambda t: (15 * t - 11) / (30 * t - 15),
        lambda t: R(30, (t - 4) / 7),
    ),
    4: (1j / sqrt(15), lambda t: -1 / (15 * t), lambda t: R(30, t / 2)),
}


def F_n(n, x):
    return sum(
        comb(n, k) * comb(n + 2 * k, 2 * k) * comb(2 * k, k) * x ** (n - k)
        for k in range(n + 1)
    )


def check_numerics():
    tol = mpf(10) ** -25
    for c, d in CASES.items():
        M = d["M"]
        t0, T, RT = TAU[c]
        assert abs(T(t0) - t0) < tol
        for t in (mpc("0.13", "0.71"), mpc("-0.21", "0.55")):
            assert abs(R(M, T(t)) - RT(t)) < mpf(10) ** -30, ("T law", c)
        r = R(M, t0)
        assert abs(r - d["R0"]()) < tol and d["rng"](r.real), ("R(tau0)", c)
        z0 = mpf(S.N(z0_root(d), 50))
        Xf = S.lambdify(z, d["X"], "mpmath")
        assert abs(Xf(z0) - r) < tol, ("X(z0)", c)
        # (C) at z0 against Sun's ordered sum
        x, t = int(d["x"]), mpf(S.Rational(d["t"]).p) / S.Rational(d["t"]).q
        g = h = mpf(0)
        n = 0
        while True:
            term = comb(2 * n, n) * F_n(n, x) * t**n
            g += term
            h += n * term
            if n > 50 and fabs(term) * (n + 1) < mpf(10) ** -38:
                break
            n += 1
        w0 = sqrt(S.lambdify(z, d["w2"], "mpmath")(z0))
        LX = z0 * diff(Xf, z0)
        DR = diff(lambda s: R(M, s), t0) / (2j * pi)
        assert abs(d["m0"] * DR / (w0 * LX) - g) < tol, ("(C)", c)
        al, be = d["ab"]
        assert abs(al * h + be * g - d["rhs"]()) < tol, ("value", c)
        Ff = S.lambdify(z, d["F"], "mpmath")
        assert Ff(z0) > 0 and w0 > 0
    print(
        "PASS 4: tau0 fixed by T, transformation laws, R(tau0) = X(z0), (C) at z0, all four values"
    )


def check_segments(samples=400):
    import numpy as np

    for c, d in CASES.items():
        z0 = float(S.N(z0_root(d)))
        U = S.lambdify(z, d["U"])
        V = S.lambdify(z, d["V"])
        X = S.lambdify(z, d["X"])
        w2 = S.lambdify(z, d["w2"])
        dX = S.lambdify(z, S.diff(d["X"], z))
        zs = np.linspace(z0 / samples, z0, samples)
        ss = np.linspace(0, 1, 101)
        for zz in zs:
            u, v = U(zz), V(zz)
            assert all(1 - u * s > 0 for s in ss) and all(
                27 * v * s / (1 - u * s) ** 3 < 1 for s in ss
            ), ("segment", c, zz)
            assert w2(zz) > 0
        sg = np.sign([dX(zz) for zz in zs])
        assert (sg == sg[0]).all(), ("X monotone", c)
    print("PASS 5: segment conditions (sampled) and monotone X")


def check_bounds():
    divs = {
        30: {1: -1, 2: -1, 3: 1, 5: 1, 6: 1, 10: 1, 15: -1, 30: -1},
        10: {1: 2, 2: 2, 5: -2, 10: -2},
    }
    rows = {
        1: (mpf(2) / 25, 0.13),
        2: (mpf(1) / 80, 0.03),
        3: (mpf(3) / 25, 0.23),
        4: (mpf(1) / 5, 0.52),
    }
    for c, (rho, bnd) in rows.items():
        M = CASES[c]["M"]
        q0 = abs(exp(2j * pi * TAU[c][0]))
        B = sum(abs(e) * dd * rho**dd / (1 - rho**dd) ** 3 for dd, e in divs[M].items())
        assert q0 < rho and B < bnd, c
    print("PASS 6: |q0| and B_M bounds of Lemma 5.3")


if __name__ == "__main__":
    check_pde()
    check_points()
    check_AB()
    check_segments()
    check_bounds()
    check_numerics()
    print("ALL CHECKS PASSED")
