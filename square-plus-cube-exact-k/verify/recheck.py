"""recheck.py: independent check (Python standard library only; shares no code with certificate.gp).

Works on E: Y^2 = X^3 + 2 with its own chord-and-tangent law in exact rational arithmetic, P = (-1, 1).
Checks: D_m (square root of the denominator of x(mP)) for m <= 40 and strong divisibility gcd(D_m, D_n) = D_gcd;
the count formula r(2 d^6) = #{m : x(mP) < 0, D_m | d} against brute force for every d <= 200; the representations
of 2 D_n^6 built from the points mP, m | n, x(mP) < 0, for n = 6, 15, 45 (each checked as x^2 + y^3 = N); and the
counts #{e | n : x(eP) < 0} = k for the examples n = 5, 15, 153, 1269 of the construction n = 3^(k-1) p.
Success: the last line printed is ALL CHECKS PASSED (exit 0); FAIL lines exit 1.
"""
from __future__ import annotations

import sys
from fractions import Fraction as Fr
from math import gcd, isqrt

if not __debug__:
    sys.exit("refusing to run under python -O")

Point = tuple[Fr, Fr] | None  # None is the point at infinity


def add(p: Point, q: Point) -> Point:
    if p is None:
        return q
    if q is None:
        return p
    (x1, y1), (x2, y2) = p, q
    if x1 == x2:
        if y1 + y2 == 0:
            return None
        lam = 3 * x1 * x1 / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    return (x3, lam * (x1 - x3) - y1)


def mul(n: int, p: Point) -> Point:
    r: Point = None
    while n:
        if n & 1:
            r = add(r, p)
        p = add(p, p)
        n >>= 1
    return r


def on_curve(p: Point) -> bool:
    return p is not None and p[1] ** 2 == p[0] ** 3 + 2


def den_root(x: Fr) -> int:
    d = isqrt(x.denominator)
    assert d * d == x.denominator, f"denominator of {x} is not a square"
    return d


def r_brute(n: int) -> int:
    """number of (x, y), x, y >= 1, with x^2 + y^3 = n"""
    c, y = 0, 1
    while y ** 3 < n:
        s = isqrt(n - y ** 3)
        c += s * s == n - y ** 3
        y += 1
    return c


def divisors(n: int) -> list[int]:
    return [e for e in range(1, n + 1) if n % e == 0]


def main() -> None:
    P: Point = (Fr(-1), Fr(1))
    assert on_curve(P)
    M = 40
    mult: list[Point] = [None]
    for _ in range(M):
        mult.append(add(mult[-1], P))
    assert all(on_curve(mult[m]) for m in range(1, M + 1))
    D = [0] + [den_root(mult[m][0]) for m in range(1, M + 1)]
    neg = [False] + [mult[m][0] < 0 for m in range(1, M + 1)]
    assert D[1:4] == [1, 2, 21] and D[6] == 553350, D[1:7]
    for m in range(1, M + 1):
        for n in range(1, M + 1):
            assert gcd(D[m], D[n]) == D[gcd(m, n)], f"strong divisibility {m} {n}"
    assert all(D[m] < D[m + 1] for m in range(1, M)), "D not increasing"
    print("D_1..D_6 =", D[1:7], "; strong divisibility for m, n <=", M)

    # the count formula against brute force for d <= 200. Truncation at m <= M rests on the paper's Lemma 4
    # (certified in certificate.gp): m in A and m >= 5 give D_m > 200, and D_1..D_4 are computed here
    for d in range(1, 201):
        f = sum(1 for m in range(1, M + 1) if neg[m] and d % D[m] == 0)
        assert r_brute(2 * d ** 6) == f, f"r(2 d^6) at d = {d}"
    print("r(2 d^6) = #{m : x(mP) < 0, D_m | d} for every d <= 200 (brute force)")

    # representations of 2 D_n^6 from the points: (x, y) = (d^3 |Y|, -d^2 X) for m | n with x(mP) < 0
    expected = {6: 2, 15: 2, 45: 3}
    for n in (6, 15, 45):
        d = den_root(mul(n, P)[0])
        N = 2 * d ** 6
        reps = []
        for e in divisors(n):
            X, Y = mul(e, P)
            if X < 0:
                x, y = d ** 3 * abs(Y), -(d ** 2) * X
                assert x.denominator == 1 and y.denominator == 1 and x > 0 and y > 0
                assert x * x + y ** 3 == N, f"representation from {e}P"
                reps.append((int(x), int(y)))
        assert len(set(reps)) == len(reps) == expected[n], f"representations at n = {n}: {len(reps)}"
        print(f"n = {n}: {len(reps)} representations of 2 D_n^6 built from the points and checked")

    # the construction n = 3^(k-1) p: exact counts
    for k, p in ((1, 5), (2, 5), (3, 17), (4, 47)):
        n = 3 ** (k - 1) * p
        cnt = sum(1 for e in divisors(n) if mul(e, P)[0] < 0)
        assert cnt == k, f"count at n = {n}: {cnt}"
        print(f"k = {k}: n = {n} has exactly {k} divisors e with x(eP) < 0")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        print(f"FAIL: {e}")
        sys.exit(1)
