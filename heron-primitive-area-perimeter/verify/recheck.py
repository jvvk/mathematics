"""Independent recheck of the finite claims, sharing no code with certificate.py.

Method: polynomial identities as symbolic identities in sympy (not by evaluation at points); row counts by
a scan over every possible smallest coordinate with a bisection for the middle one (not a divisor list);
the seed facts recomputed from the factored forms.  Run:  python3 recheck.py   (needs sympy)
"""

from math import gcd, isqrt

import sympy as sp

if not __debug__:
    raise SystemExit(
        "refusing to run under python -O: the checks are assert statements"
    )

m, n, T, x, y, z, c = sp.symbols("m n T x y z c")


def zero(e) -> bool:
    return sp.expand(e) == 0


def prop1() -> None:
    t, v, w = m**2 - n**2, n * (2 * m + n), m**2 + m * n + n**2
    b = t + v
    assert zero(b - m * (m + 2 * n)) and zero(t**2 + t * v + v**2 - w**2)
    R = [
        (v**2, t * b / 2, t * b / 2),
        (t**2, v * b / 2, v * b / 2),
        (t * v, m**2 * (m - n) * (2 * m + n) / 2, n * (m + n) * (m + 2 * n) ** 2 / 2),
    ]
    for r in R:
        assert zero(sum(r) - w**2) and zero(sp.Mul(*r) - (t * v * b / 2) ** 2)
    e2, e3 = R[2][1], R[2][2]
    plus, minus = (t**2 + v**2 + (t - v) * w) / 2, (t**2 + v**2 - (t - v) * w) / 2
    assert (zero(e2 - plus) and zero(e3 - minus)) or (
        zero(e2 - minus) and zero(e3 - plus)
    )
    D = 4 * ((w**2 - 4 * t * v) ** 2 - t * v * b**2 / 4)
    assert zero(
        D
        - (m**2 - 2 * m * n - 2 * n**2) ** 2
        * (m**2 - 8 * m * n - 5 * n**2)
        * (4 * m**2 - 2 * m * n - 5 * n**2)
    )
    X = sp.Rational(4, 3)
    assert (X**2 - 8 * X - 5) * (4 * X**2 - 2 * X - 5) == sp.Rational(25, 9) ** 2
    print("recheck Prop 1 and Remark 1 identities (symbolic): OK")


def lemma2() -> None:
    a, b_, c_, d = m + 19 * n, 5 * m + 18 * n, 50 * n - 3 * m, 19 * m - 60 * n
    S, N = 703703 * m * n, 117100714500 * m * n * a * b_ * c_ * d
    rows = [
        (13167 * m * a, 38500 * n * b_, 231 * c_ * d),
        (1386 * m * b_, 36575 * n * d, 2310 * a * c_),
        (3850 * m * c_, 13167 * n * d, 2310 * a * b_),
        (456533 * m * n, 450 * a * d, 570 * b_ * c_),
        (69300 * m * n, 1155 * a * d, 1463 * b_ * c_),
    ]
    for r in rows:
        assert zero(sum(r) - S) and zero(sp.Mul(*r) - N)
    assert zero(S * N - (3379530 * m * n) ** 2 * 7215 * a * b_ * c_ * d)
    f = 7215 * (T + 19) * (5 * T + 18) * (50 - 3 * T) * (19 * T - 60)
    assert sp.discriminant(f, T) != 0
    print("recheck Lemma 2 identities (symbolic), f squarefree: OK")
    return rows, S


def seed(rows, S) -> None:
    m0, n0 = 55129906250269197309115, 3552340753025002787691
    w0 = 1750729549625150227918999841558425242540553711950
    assert sp.gcd(m0, n0) == 1 and sp.Rational(60, 19) < sp.Rational(
        m0, n0
    ) < sp.Rational(50, 3)
    f0 = (
        7215
        * (m0 + 19 * n0)
        * (5 * m0 + 18 * n0)
        * (50 * n0 - 3 * m0)
        * (19 * m0 - 60 * n0)
    )
    assert isqrt(f0) == w0 and w0 * w0 == f0
    sub = {m: m0, n: n0}
    S0 = int(S.subs(sub))
    num = [[int(sp.expand(S - e).subs(sub)) for e in r] for r in rows]
    assert [gcd(*r) for r in num] == [1155] * 5
    tri = {tuple(sorted(k // 1155 for k in r)) for r in num}
    assert len(tri) == 5 and all(sp.gcd_list(list(t)) == 1 for t in tri)
    assert 2 * S0 // 1155 == 238637827161665011563091542896568300869901542218
    s = S0 // 1155
    A = sp.Rational(3379530 * m0 * n0 * w0, 1155**2)
    assert A.q == 1 and all(s * (s - p) * (s - q) * (s - r) == A**2 for p, q, r in tri)
    for p in (31, 71):
        assert sp.isprime(p)
        fp = sp.Poly(
            7215 * (T + 19) * (5 * T + 18) * (50 - 3 * T) * (19 * T - 60), T, modulus=p
        )
        assert sp.degree(sp.gcd(fp, fp.diff(T))) == 0 and fp.degree() == 4
        assert (m0 * pow(n0, -1, p) + 19) % p == 0 and w0 % p == 0
    for u, v in ((1, 0), (0, 1)):
        g = [
            sp.gcd_list([int(sp.expand(S - e).subs({m: u, n: v})) for e in r])
            for r in rows
        ]
        assert g == {(1, 0): [13167, 6930, 11550, 8550, 21945],
                     (0, 1): [693000, 2194500, 790020, 513000, 1316700]}[(u, v)]
    print(
        "recheck seed: coprime, interval, square, gcds 1155, five primitive triangles, P0, area, p = 31, 71: OK"
    )


def scan(s: int, N: int) -> list[tuple[int, int, int]]:
    """Rows x <= y <= z with x + y + z = s and xyz = N, primitive; by bisection on y."""
    out = []
    for x0 in range(1, s // 3 + 1):
        if N % x0:
            continue
        lo, hi = x0, (s - x0) // 2
        while lo < hi:
            mid = (lo + hi) // 2
            if x0 * mid * (s - x0 - mid) < N:
                lo = mid + 1
            else:
                hi = mid
        y0 = lo
        if x0 * y0 * (s - x0 - y0) == N and gcd(s - x0, s - y0, x0 + y0) == 1:
            out.append((x0, y0, s - x0 - y0))
    return out


def counts() -> None:
    for m0, n0, j, k in ((34, 21, 1, 3), (33, 19, 1, 2), (33, 19, 2, 1)):
        t, v = m0 * m0 - n0 * n0, n0 * (2 * m0 + n0)
        w = m0 * m0 + m0 * n0 + n0 * n0
        s, N = j * w * w, j**3 * (t * v * (t + v) // 2) ** 2
        rows = scan(s, N)
        assert len(rows) == k, (m0, n0, j, rows)
        p = sp.factorint(N)
        assert all(e == 2 for q, e in p.items() if q > 5)
        print("   ", (m0, n0, j), "s0 =", s, "N0 =", N, "rows", rows)
    assert (
        scan(1369, (7 * 33 * 40 // 2) ** 2)
        and len(scan(1369, (7 * 33 * 40 // 2) ** 2)) == 4
        and (60, 385, 924) in scan(1369, (7 * 33 * 40 // 2) ** 2)
    )
    M = 30 * 2**70
    assert M > 3 * 15176875965134083200 and M > 8627858
    # 98 is the least perimeter with three primitive triangles sharing an area: search by sides.
    seen: dict[tuple[int, int], int] = {}
    for P in range(4, 100, 2):
        for a1 in range(1, P // 3 + 1):
            for b1 in range(a1, (P - a1) // 2 + 1):
                c1 = P - a1 - b1
                if c1 >= a1 + b1 or gcd(gcd(a1, b1), c1) != 1:
                    continue
                q = P * (P - 2 * a1) * (P - 2 * b1) * (P - 2 * c1)
                if isqrt(q) ** 2 == q and q % 16 == 0:
                    seen[(P, isqrt(q) // 4)] = seen.get((P, isqrt(q) // 4), 0) + 1
    assert max(v for (P, _), v in seen.items() if P < 98) <= 2 and seen[(98, 420)] == 3
    print("recheck exact counts 3, 2, 1 by full scan; four rows at (4,3); M; least perimeter 98: OK")


def ray() -> None:
    s = x + y + z
    e = x * y + y * z + z * x
    cc = x * y * z / s**3
    X, Y = -4 * e / s**2, 4 * (x - y) * (y - z) * (z - x) / s**3
    assert sp.simplify(Y**2 - (X**3 + X**2 - 72 * cc * X - 64 * cc - 432 * cc**2)) == 0
    disc = sp.discriminant(T**3 + T**2 - 72 * c * T - 64 * c - 432 * c**2, T)
    assert zero(disc - 256 * c * (1 - 27 * c) ** 3)
    print("recheck curve model (1) and its discriminant (symbolic): OK")


if __name__ == "__main__":
    prop1()
    rows, S = lemma2()
    seed(rows, S)
    counts()
    ray()
    print("RECHECK PASSED")
