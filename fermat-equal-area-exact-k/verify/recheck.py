"""Independent recheck for "Areas shared by exactly k Pythagorean triangles" (standard library, Python 3.10+).

Shares no code with certificate.gp. e_n is computed as the least integer
that scales the n-th rational triangle of area 6 to integer sides, and T(N) is counted from Euclid's
parametrisation alone (one triangle per (d, m, n) with N = d^2 m n (m - n)(m + n), m > n > 0 coprime of opposite
parity), with our own factoring.

Checks: (1) the multiples nQ, Q = (25/4, -35/8) on y^2 = x^3 - 36x, give rational triangles of area 6, and
e_n = (denominator of x(nQ))^(1/2) / 2 for n <= 60 (Step 2); (2) T(6 e_n^2) = tau(n) for n <= NCOUNT, and the
triangles found are exactly the scaled triangles of the points mQ, m | n; (3) the Euclid count agrees with a
brute force over legs for every N <= 5000; (4) no N with 6 not dividing N is the area of an integer right triangle
(N <= 5000). Run: python3 -I recheck.py   (about 3 minutes; --quick stops the count at n = 5, a few seconds)
Success: the last line printed is ALL CHECKS PASSED (exit 0); FAIL (exit 1) or ERROR (exit 2) otherwise.
"""
from __future__ import annotations

import math
import random
import sys
from fractions import Fraction as Fr

NMAX = 60
NCOUNT = 6
Pt = tuple[Fr, Fr] | None


def add(p: Pt, q: Pt) -> Pt:
    """Group law on y^2 = x^3 - 36x (None is the point at infinity)."""
    if p is None:
        return q
    if q is None:
        return p
    (x1, y1), (x2, y2) = p, q
    if x1 == x2 and y1 == -y2:
        return None
    lam = (3 * x1 * x1 - 36) / (2 * y1) if p == q else (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    return (x3, lam * (x1 - x3) - y1)


def qsqrt(q: Fr) -> Fr:
    assert q >= 0, f"{q} is negative, not a rational square"
    a, b = math.isqrt(q.numerator), math.isqrt(q.denominator)
    assert a * a == q.numerator and b * b == q.denominator, f"{q} is not a rational square"
    return Fr(a, b)


def triangle(p: tuple[Fr, Fr]) -> tuple[Fr, Fr, Fr]:
    """x = (c/2)^2, x + 6 = ((a+b)/2)^2, x - 6 = ((a-b)/2)^2; legs sorted, hypotenuse last."""
    x = p[0]
    c, s, t = 2 * qsqrt(x), qsqrt(x - 6), qsqrt(x + 6)
    a, b = t - s, t + s
    assert a > 0 and a * a + b * b == c * c and a * b / 2 == 6
    return (a, b, c)


def least_scale(tri: tuple[Fr, Fr, Fr]) -> int:
    return math.lcm(*(q.denominator for q in tri))


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):  # deterministic below 3.3e24
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho(n: int) -> int:
    while True:
        c, x = random.randrange(1, n), random.randrange(2, n)
        y, g = x, 1
        while g == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            g = math.gcd(abs(x - y), n)
        if g != n:
            return g


def factor(n: int, out: dict[int, int] | None = None) -> dict[int, int]:
    out = {} if out is None else out
    p = 2
    while p < 10 ** 4 and p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n == 1:
        return out
    if n < 10 ** 8 or is_prime(n):
        if n >= 3 * 10 ** 24:
            raise ValueError("prime beyond the deterministic Miller-Rabin range")
        out[n] = out.get(n, 0) + 1
        return out
    d = rho(n)
    factor(d, out)
    factor(n // d, out)
    return out


def divisors(f: dict[int, int]) -> list[int]:
    ds = [1]
    for p, e in f.items():
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return ds


def euclid(N: int) -> list[tuple[int, int, int]]:
    """All integer right triangles (a < b, c) of area N, via N = d^2 m n (m - n)(m + n)."""
    f = factor(N)
    out = set()
    for d in divisors({p: e // 2 for p, e in f.items() if e >= 2}):
        M = N // (d * d)
        fM = dict(f)
        for p, e in factor(d).items():
            fM[p] -= 2 * e
        for n in divisors({p: e for p, e in fM.items() if e}):
            if 2 * n ** 3 > M:  # m > n gives M = m n (m^2 - n^2) >= 2 n^3 (m = n + 1 at least)
                continue
            lo, hi = n + 1, n + 2
            while hi * n * (hi * hi - n * n) < M:
                hi *= 2
            while lo < hi:  # least m > n with m n (m^2 - n^2) >= M
                mid = (lo + hi) // 2
                if mid * n * (mid * mid - n * n) < M:
                    lo = mid + 1
                else:
                    hi = mid
            m = lo
            if m * n * (m * m - n * n) == M and math.gcd(m, n) == 1 and (m - n) % 2:
                a, b = sorted((d * (m * m - n * n), 2 * d * m * n))
                out.add((a, b, d * (m * m + n * n)))
    return sorted(out)


def brute(N: int) -> list[tuple[int, int, int]]:
    out = []
    for a in range(1, math.isqrt(2 * N) + 1):
        if (2 * N) % a == 0:
            b = 2 * N // a
            if a < b:
                c = math.isqrt(a * a + b * b)
                if c * c == a * a + b * b:
                    out.append((a, b, c))
    return out


def tau(n: int) -> int:
    return sum(1 for d in range(1, n + 1) if n % d == 0)


def main() -> int:
    Q = (Fr(25, 4), Fr(-35, 8))
    pts, R = [], None
    for n in range(1, NMAX + 1):
        R = add(R, Q)
        assert R is not None and R[1] ** 2 == R[0] ** 3 - 36 * R[0], f"nQ off the curve at n = {n}"
        pts.append(R)
    tris = [triangle(p) for p in pts]
    e = [least_scale(t) for t in tris]
    for n, (p, en) in enumerate(zip(pts, e), 1):
        D = math.isqrt(p[0].denominator)
        assert D * D == p[0].denominator and D % 2 == 0 and en == D // 2, f"e_n != D_n / 2 at n = {n}"
    print("e_1..e_5 =", e[:5])
    print(f"e_n = D_n / 2 for n <= {NMAX}; every nQ gives a rational triangle of area 6")
    assert e[:2] == [1, 70]

    ncount = 5 if "--quick" in sys.argv else NCOUNT
    for n in range(1, ncount + 1):
        N = 6 * e[n - 1] ** 2
        found = euclid(N)
        want = sorted(tuple(sorted((int(q * e[n - 1]) for q in tris[m - 1][:2]))) + (int(tris[m - 1][2] * e[n - 1]),)
                      for m in range(1, n + 1) if n % m == 0)
        assert len(found) == tau(n), f"T(6 e_n^2) = {len(found)} != tau({n}) = {tau(n)}"
        assert found == want, f"the triangles of area 6 e_n^2 are not the scaled points mQ, m | n, at n = {n}"
        print(f"n = {n}: T(6 e_n^2) = {len(found)} = tau(n); the triangles are the scaled points mQ, m | n")

    for N in range(1, 5001):
        b = brute(N)
        assert euclid(N) == b, f"Euclid count disagrees with brute force at N = {N}"
        assert not b or N % 6 == 0, f"area {N} not divisible by 6"
    print("Euclid count = brute force for every N <= 5000; every area found is divisible by 6")
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    if not __debug__:  # assertions are the checks: refuse to run with -O
        print("FAIL: run without -O (assertions disabled)")
        sys.exit(1)
    random.seed(1)
    try:
        sys.exit(main())
    except AssertionError as err:
        print("FAIL:", err)
        sys.exit(1)
    except Exception as err:  # an unexpected error is not a verdict
        print("ERROR:", type(err).__name__, err)
        sys.exit(2)
