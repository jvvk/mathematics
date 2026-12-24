"""Independent recheck for "Integers that are sums of two positive cubes in exactly k ways" (standard library only, Python 3.10+).

Shares no code or model with certificate.gp: the group law is the chord-and-tangent law on the
cubic C: u^3 + v^3 = 9 itself (identity O = [1:-1:0], so P + Q is the swap of the third point on
the line PQ), not the Weierstrass model. Factoring is our own Pollard rho.

Checks: (1) the multiples nP of P = (2, 1) for n <= NMAX lie on C; their denominators W_n and the
positive indices; (2) every W_n, 2 <= n <= NMAX, has a prime factor dividing no earlier W_m, and it
is not 3 for n > 3; (3) r(9 D_k^3) = k for k <= 3 by listing the pairs; (4) r(9 d^3) for d <= 400
by brute force agrees with the count #{j : W_{n_j} | d}; (5) no N = 3 mod 9 is a sum of two cubes.
Version 2 (differences, Section 6): (6) the mixed indices (U_n V_n < 0); (7) r-(9 D'_k^3) = k for k <= 3
by listing the pairs; (8) r-(9 d^3) for d <= 400 by brute force agrees with #{mixed n : W_n | d};
(9) no N = 3 mod 9 is a difference of two cubes.
Run: python3 -I recheck.py   (exit 0 and ALL CHECKS PASSED on success)
"""
from __future__ import annotations

import math
import random
import sys
from fractions import Fraction as Fr

M = 9
NMAX = 60
Point = tuple[Fr, Fr] | None  # None is the identity O = [1:-1:0]


def on_curve(p: Point) -> bool:
    return p is None or p[0] ** 3 + p[1] ** 3 == M


def third(p: tuple[Fr, Fr], q: tuple[Fr, Fr]) -> Point:
    """Third intersection of C with the line through p and q (the tangent if p == q)."""
    u1, v1 = p
    if p == q:
        d1, d2 = -v1 * v1, u1 * u1  # tangent direction, orthogonal to the gradient (3u^2, 3v^2)
    else:
        d1, d2 = q[0] - u1, q[1] - v1
    a = d1 ** 3 + d2 ** 3          # leading coefficient of F(p + t d) in t
    if a == 0:
        return None                # the line is parallel to (1, -1): it meets C again at O
    b = 3 * (u1 * d1 * d1 + v1 * d2 * d2)
    t3 = -b / a - (0 if p == q else 1)  # roots: 0 and 1 (chord) or 0 twice (tangent)
    return (u1 + t3 * d1, v1 + t3 * d2)


def add(p: Point, q: Point) -> Point:
    if p is None:
        return q
    if q is None:
        return p
    if p == (q[1], q[0]):          # q = -p (negation is the swap)
        return None
    r = third(p, q)
    return None if r is None else (r[1], r[0])  # the line through O and r meets C again at swap(r)


def is_probable_prime(n: int) -> bool:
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
    if n % 2 == 0:
        return 2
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
    while p < 10 ** 4 and p * p <= n:  # trial division; rho only ever sees n with all prime factors > 10^4
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if 1 < n < 10 ** 8:  # no factor below min(10^4, sqrt(n)), so n is prime
        out[n] = out.get(n, 0) + 1
        return out
    if n == 1:
        return out
    if is_probable_prime(n):
        if n >= 3 * 10 ** 24:
            raise ValueError("prime certificate needed beyond the deterministic range")
        out[n] = out.get(n, 0) + 1
        return out
    d = rho(n)
    factor(d, out)
    factor(n // d, out)
    return out


def icbrt(n: int) -> int:
    """Floor of the real cube root of n >= 0 (integer Newton iteration)."""
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 2) // 3)  # x^3 >= n
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            break
        x = y
    while x ** 3 > n:
        x -= 1
    while (x + 1) ** 3 <= n:
        x += 1
    return x


def pairs(n: int) -> list[tuple[int, int]]:
    """All x <= y, x, y >= 1, x^3 + y^3 = n, via s = x + y | n, n < s^3 <= 4n."""
    f = sorted(factor(n).items())
    half = len(f) // 2
    def divs(fs: list[tuple[int, int]]) -> list[int]:
        ds = [1]
        for p, e in fs:
            ds = [d * p ** i for d in ds for i in range(e + 1)]
        return ds
    left, right = divs(f[:half]), sorted(divs(f[half:]))
    lo, hi = icbrt(n), icbrt(4 * n)
    import bisect
    found = []
    for a in left:
        for b in right[bisect.bisect_right(right, lo // a): bisect.bisect_right(right, hi // a)]:
            s = a * b
            if not (n < s ** 3 <= 4 * n):
                continue
            q, r = divmod(n, s)          # x^2 - xy + y^2 = n/s, and (x+y)^2 - 3xy ...: 3 t^2 = 4n/s - s^2
            z = 4 * q - s * s
            if r or z < 0 or z % 3:
                continue
            t = math.isqrt(z // 3)
            if 3 * t * t == z and (s - t) % 2 == 0 and t < s:
                x, y = (s - t) // 2, (s + t) // 2
                assert x ** 3 + y ** 3 == n
                found.append((x, y))
    return sorted(found)


def brute(n: int) -> int:
    c, x = 0, 1
    while 2 * x ** 3 <= n:
        y = icbrt(n - x ** 3)
        c += y ** 3 == n - x ** 3
        x += 1
    return c


def dpairs(n: int) -> list[tuple[int, int]]:
    """All x > y >= 1 with x^3 - y^3 = n, via e = x - y | n, e^3 < n: 3y^2 + 3ey + e^2 = n/e."""
    f = sorted(factor(n).items())
    ds = [1]
    for p, e in f:
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    found = []
    for e in ds:
        if e ** 3 >= n:
            continue
        m = n // e
        disc = 12 * m - 3 * e * e      # (6y + 3e)^2 = 12 m - 3 e^2
        if disc <= 0:
            continue
        s = math.isqrt(disc)
        if s * s == disc and (s - 3 * e) % 6 == 0 and s > 3 * e:
            y = (s - 3 * e) // 6
            x = y + e
            assert x ** 3 - y ** 3 == n
            found.append((x, y))
    return sorted(found)


def dbrute(n: int) -> int:
    """x^3 - y^3 = n with x > y >= 1; then n >= 3y^2 + 3y + 1, so y <= sqrt(n/3)."""
    c, y = 0, 1
    while 3 * y * y + 3 * y + 1 <= n:
        x = icbrt(n + y ** 3)
        c += x ** 3 == n + y ** 3
        y += 1
    return c


def main() -> int:
    P = (Fr(2), Fr(1))
    pts, R = [], None
    for n in range(1, NMAX + 1):
        R = add(R, P)
        assert R is not None and on_curve(R), f"nP off the curve at n = {n}"
        pts.append(R)
    W = [math.lcm(p[0].denominator, p[1].denominator) for p in pts]
    for p, w in zip(pts, W):
        assert math.gcd(math.gcd(p[0].numerator * (w // p[0].denominator), p[1].numerator * (w // p[1].denominator)), w) == 1
    pos = [n for n, p in enumerate(pts, 1) if p[0] > 0 and p[1] > 0]
    print("W_1..W_8 =", W[:8])
    print(f"positive indices n <= {NMAX}:", pos)
    assert W[:3] == [1, 7, 438] and pos[:4] == [1, 6, 8, 13]
    assert pos == [1, 6, 8, 13, 15, 18, 20, 22, 25, 27, 29, 32, 34, 39, 41, 46, 48, 53, 55, 60], "positive indices differ from the Table 1 caption"
    assert W[5] == 348671682660 and W[5] % 7 == 0 and W[5] % 438 == 0, "W_6 as in Table 1, divisible by W_2 and W_3"

    for n in range(2, NMAX + 1):
        w = W[n - 1]
        for m in range(1, n):
            g = math.gcd(w, W[m - 1])
            while g > 1:
                w //= g
                g = math.gcd(w, W[m - 1])
        assert w > 1, f"no primitive divisor at n = {n}"
        assert n <= 3 or w % 3, f"primitive part divisible by 3 at n = {n}"
    print(f"every W_n, 2 <= n <= {NMAX}, has a primitive prime divisor, none equal to 3 for n > 3")

    for k in (1, 2, 3):
        D = math.lcm(*(W[pos[j] - 1] for j in range(k)))
        for d in (D, 3 * D):
            got = pairs(9 * d ** 3)
            assert len(got) == k, f"r(9 d^3) = {len(got)} != {k} at k = {k}, d = {d}"
            want = sorted(tuple(sorted((int(p[0] * d), int(p[1] * d)))) for p in (pts[pos[j] - 1] for j in range(k)))
            assert got == want, f"pairs at k = {k} are not the multiples n_1..n_k"
        assert D == {1: 1, 2: 348671682660, 3: 30365509796406018615818250790620}[k], f"D_{k} differs from the paper"
        print(f"k = {k}: D_k = {D}, r(9 D_k^3) = r(9 (3 D_k)^3) = {k}, pairs = the points n_1 P..n_k P")

    for d in range(1, 401):
        predicted = sum(1 for n in pos if d % W[n - 1] == 0)
        assert brute(9 * d ** 3) == predicted == len(pairs(9 * d ** 3)), f"count formula fails at d = {d}"
    print("r(9 d^3) = #{j : W_{n_j} | d} for d <= 400 (brute force, divisor method and formula agree)")

    cubes = {x ** 3 % 9 for x in range(9)}
    assert all((a + b) % 9 != 3 for a in cubes for b in cubes)
    print("no N = 3 mod 9 is a sum of two cubes (cubes mod 9 are 0, 1, 8)")

    mixed = [n for n, p in enumerate(pts, 1) if p[0] * p[1] < 0]
    print(f"mixed indices n <= {NMAX}:", mixed)
    assert mixed[:6] == [2, 3, 4, 5, 7, 9]
    assert mixed[:10] == [2, 3, 4, 5, 7, 9, 10, 11, 12, 14], "mixed indices differ from Section 6"
    assert math.lcm(*(W[mixed[j] - 1] for j in range(4))) == 2099269404447222, "D'_4 differs from the paper"
    assert sorted(pos + mixed) == list(range(1, NMAX + 1)), "every multiple is positive or mixed"
    for k in (1, 2, 3):
        D = math.lcm(*(W[mixed[j] - 1] for j in range(k)))
        for d in (D, 3 * D):
            got = dpairs(9 * d ** 3)
            assert len(got) == k, f"r-(9 d^3) = {len(got)} != {k} at k = {k}, d = {d}"
            want = sorted((int(max(p) * d), int(-min(p) * d)) for p in (pts[mixed[j] - 1] for j in range(k)))
            assert got == want, f"difference pairs at k = {k} are not the multiples n'_1..n'_k"
        assert D == {1: 7, 2: 3066, 3: 39591258}[k], f"D'_{k} differs from the paper"
        print(f"k = {k}: D'_k = {D}, r-(9 D'_k^3) = r-(9 (3 D'_k)^3) = {k}, pairs = the mixed points n'_1 P..n'_k P")
    for d in range(1, 401):
        predicted = sum(1 for n in mixed if d % W[n - 1] == 0)
        assert dbrute(9 * d ** 3) == predicted == len(dpairs(9 * d ** 3)), f"difference count fails at d = {d}"
    print("r-(9 d^3) = #{mixed n : W_n | d} for d <= 400 (brute force, divisor method and formula agree)")
    assert all((a - b) % 9 != 3 for a in cubes for b in cubes)
    print("no N = 3 mod 9 is a difference of two cubes")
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
