"""Independent recheck for Theorem 3 (120-degree triangles) of "Areas shared by exactly k Pythagorean triangles",
v2 (standard library, Python 3.10+). Shares no code with certificate120.gp.

T120(K) is the number of unordered pairs {a, b} of positive integers with ab = K and a^2 + ab + b^2 a square.
e_n is computed as the least integer scaling the n-th rational triangle (ab = 20) to integer sides.
Checks: (1) the multiples nQ, Q = (361/16, 4389/64) on y^2 = x(x+5)(x-15), give rational 120-degree triangles with
ab = 20, and e_n = (denominator of x(nQ))^(1/2) / 2 for n <= 40; (2) T120(20 e_n^2) = tau(n) for n <= 5 by a
divisor-pair count with our own factoring, and for n <= 3 also from the Eisenstein parametrisation
(d(m^2-k^2), d(2mk+k^2)), m > k > 0 coprime, m - k prime to 3; in both, the triangles are exactly the scaled
triangles of the points mQ, m | n; (3) the parametrisation count equals the divisor-pair count for every K <= 20000.
Run: python3 -I recheck120.py   (under a minute)
Success: the last line printed is ALL CHECKS PASSED (exit 0); FAIL (exit 1) or ERROR (exit 2) otherwise.
"""
from __future__ import annotations

import math
import random
import sys
from fractions import Fraction as Fr

NMAX = 40
NPAIRS = 5
NPARAM = 3
Pt = tuple[Fr, Fr] | None


def add(p: Pt, q: Pt) -> Pt:
    """Group law on y^2 = x^3 - 10x^2 - 75x (None is the point at infinity)."""
    if p is None:
        return q
    if q is None:
        return p
    (x1, y1), (x2, y2) = p, q
    if x1 == x2 and y1 == -y2:
        return None
    lam = (3 * x1 * x1 - 20 * x1 - 75) / (2 * y1) if p == q else (y2 - y1) / (x2 - x1)
    x3 = lam * lam + 10 - x1 - x2
    return (x3, lam * (x1 - x3) - y1)


def on_curve(p: tuple[Fr, Fr]) -> bool:
    x, y = p
    return y * y == x * (x + 5) * (x - 15)


def qsqrt(q: Fr) -> Fr:
    assert q >= 0, f"{q} is negative, not a rational square"
    a, b = math.isqrt(q.numerator), math.isqrt(q.denominator)
    assert a * a == q.numerator and b * b == q.denominator, f"{q} is not a rational square"
    return Fr(a, b)


def triangle(p: tuple[Fr, Fr]) -> tuple[Fr, Fr, Fr]:
    """x = (c/2)^2, x + 5 = ((a+b)/2)^2, x - 15 = ((b-a)/2)^2; a < b, c opposite the 120-degree angle."""
    x = p[0]
    c, s, t = 2 * qsqrt(x), qsqrt(x - 15), qsqrt(x + 5)
    a, b = t - s, t + s
    assert a > 0 and a * a + a * b + b * b == c * c and a * b == 20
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


def is_square(n: int) -> bool:
    r = math.isqrt(n)
    return r * r == n


def pairs(K: int) -> list[tuple[int, int]]:
    """Unordered {a, b}, a <= b, ab = K, a^2 + ab + b^2 a square."""
    out = []
    for a in divisors(factor(K)) if K > 1 else [1]:
        b = K // a
        if a <= b and is_square(a * a + a * b + b * b):
            out.append((a, b))
    return sorted(out)


def param(K: int) -> list[tuple[int, int]]:
    """The same pairs from the Eisenstein parametrisation: K = d^2 k (m - k)(m + k)(2m + k)."""
    f = factor(K) if K > 1 else {}
    out = set()
    for d in divisors({p: e // 2 for p, e in f.items() if e >= 2}):
        M = K // (d * d)
        fM = dict(f)
        for p, e in (factor(d) if d > 1 else {}).items():
            fM[p] -= 2 * e
        for k in divisors({p: e for p, e in fM.items() if e}):
            g = lambda m: k * (m - k) * (m + k) * (2 * m + k)
            if g(k + 1) > M:
                continue
            lo, hi = k + 1, k + 2
            while g(hi) < M:
                hi *= 2
            while lo < hi:
                mid = (lo + hi) // 2
                if g(mid) < M:
                    lo = mid + 1
                else:
                    hi = mid
            m = lo
            if g(m) == M and math.gcd(m, k) == 1 and (m - k) % 3:
                out.add(tuple(sorted((d * (m * m - k * k), d * (2 * m * k + k * k)))))
    return sorted(out)


def tau(n: int) -> int:
    return sum(1 for d in range(1, n + 1) if n % d == 0)


def main() -> int:
    P = (Fr(-1), Fr(8))
    assert on_curve(P)
    Q = add(P, P)
    assert Q == (Fr(361, 16), Fr(4389, 64)), f"2P = {Q}"
    pts, R = [], None
    for n in range(1, NMAX + 1):
        R = add(R, Q)
        assert R is not None and on_curve(R), f"nQ off the curve at n = {n}"
        pts.append(R)
    tris = [triangle(p) for p in pts]
    e = [least_scale(t) for t in tris]
    for n, (p, en) in enumerate(zip(pts, e), 1):
        D = math.isqrt(p[0].denominator)
        assert D * D == p[0].denominator and D % 2 == 0 and en == D // 2, f"e_n != D_n / 2 at n = {n}"
    assert e[:2] == [2, 17556], f"e_1, e_2 = {e[:2]}"
    assert tuple(int(q * 2) for q in tris[0]) == (5, 16, 19)
    print("e_1..e_3 =", e[:3])
    print(f"e_n = D_n / 2 for n <= {NMAX}; every nQ gives a rational 120-degree triangle with ab = 20")

    for n in range(1, NPAIRS + 1):
        K = 20 * e[n - 1] ** 2
        want = sorted(tuple(sorted(int(q * e[n - 1]) for q in tris[m - 1][:2])) for m in range(1, n + 1) if n % m == 0)
        found = pairs(K)
        assert len(found) == tau(n), f"T120(20 e_n^2) = {len(found)} != tau({n}) = {tau(n)}"
        assert found == want, f"the triangles at n = {n} are not the scaled points mQ, m | n"
        if n <= NPARAM:
            assert param(K) == want, f"parametrisation count disagrees at n = {n}"
        print(f"n = {n}: T120(20 e_n^2) = {len(found)} = tau(n); the triangles are the scaled points mQ, m | n"
              + (" (also by the parametrisation)" if n <= NPARAM else ""))

    for K in range(1, 20001):
        assert param(K) == pairs(K), f"parametrisation and divisor pairs disagree at K = {K}"
    print("parametrisation = divisor-pair count for every K <= 20000")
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
