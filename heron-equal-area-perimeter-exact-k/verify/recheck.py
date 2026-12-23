"""recheck.py: independent check (Python standard library only; shares no code with certificate.gp).

Works on the cubic C: 36xyz = (x+y+z)^3 itself, with its own chord-and-tangent law (origin O = (1:-1:0)), and
never uses the isogenous curve. Checks: the positive multiples of G = (3:2:1) are the odd ones; the least
perimeter pi_m making the triangle of mG integral (computed from the sides); pi_m | pi_n <=> m | n for odd m, n;
H(pi_n, pi_n^2/24) = tau(n) for odd n <= 9 by an exact count with its own factoring, the triangles being those of
mG, m | n; agreement with brute force for every perimeter P <= 2400; H(12*2^j, 6*4^j) = 1; odd perimeters have
irrational area. Success: the last line printed is ALL CHECKS PASSED (exit 0); FAIL lines exit 1.
"""

from __future__ import annotations

import random
import sys
from fractions import Fraction as Fr
from math import gcd, isqrt, lcm

if not __debug__:
    sys.exit("run without -O: the checks use assert")

Point = tuple[int, int, int]


def F(p: Point) -> int:
    x, y, z = p
    return 36 * x * y * z - (x + y + z) ** 3


def grad(p: Point) -> Point:
    x, y, z = p
    t = 3 * (x + y + z) ** 2
    return (36 * y * z - t, 36 * x * z - t, 36 * x * y - t)


def norm(p: Point) -> Point:
    g = 0
    for c in p:
        g = gcd(g, c)
    q = tuple(c // g for c in p)
    first = next(c for c in q if c)
    return q if first > 0 else tuple(-c for c in q)  # type: ignore[return-value]


def comb(a: int, p: Point, b: int, q: Point) -> Point:
    return (a * p[0] + b * q[0], a * p[1] + b * q[1], a * p[2] + b * q[2])


def third(p: Point, q: Point) -> Point:
    """Third point of C on the line through p and q (p != q): F(lp + mq) = lm(B l + C m)."""
    g1, g2 = F(comb(1, p, 1, q)), F(comb(1, p, -1, q))
    B, C = (g1 - g2) // 2, (g1 + g2) // 2
    return norm(comb(C, p, -B, q))


def tangent_third(p: Point) -> Point:
    l = grad(p)
    for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        q = (
            l[1] * e[2] - l[2] * e[1],
            l[2] * e[0] - l[0] * e[2],
            l[0] * e[1] - l[1] * e[0],
        )
        if any(q) and norm(q) != norm(p):
            break
    g1, g2 = F(comb(1, p, 1, q)), F(comb(-1, p, 1, q))
    C, D = (g1 - g2) // 2, (g1 + g2) // 2  # F(lp + mq) = m^2 (C l + D m)
    return norm(comb(-D, p, C, q))


O: Point = (1, -1, 0)


def star(p: Point, q: Point) -> Point:
    return tangent_third(p) if norm(p) == norm(q) else third(p, q)


def add(p: Point, q: Point) -> Point:
    if norm(p) == O:
        return norm(q)
    if norm(q) == O:
        return norm(p)
    t = star(p, q)
    return O if t == O else star(O, t)


def positive(p: Point) -> bool:
    return all(c > 0 for c in p) or all(c < 0 for c in p)


def unit_sides(p: Point) -> list[Fr]:
    """Sides of the triangle of a positive point at perimeter 1: a_i = (1 - xi_i)/2."""
    s = sum(p)
    return sorted(Fr(s - c, 2 * s) for c in p)


def least_perimeter(p: Point) -> int:
    """Least integer P with integer sides; the area P^2/24 there must be an integer (Lemma 4), which is asserted."""
    d = 1
    for a in unit_sides(p):
        d = lcm(d, a.denominator)
    assert (d * d) % 24 == 0, f"least perimeter {d} gives a non-integral area"
    return d


# --- factoring (Miller-Rabin and Pollard rho) ---
def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho(n: int) -> int:
    if n % 2 == 0:
        return 2
    rng = random.Random(n)
    while True:
        x = y = rng.randrange(2, n)
        c = rng.randrange(1, n)
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = gcd(abs(x - y), n)
        if d != n:
            return d


def factor(n: int, out: dict[int, int] | None = None) -> dict[int, int]:
    out = {} if out is None else out
    if n == 1:
        return out
    if is_prime(n):
        out[n] = out.get(n, 0) + 1
        return out
    d = rho(n)
    factor(d, out)
    factor(n // d, out)
    return out


def divisors(fac: dict[int, int]) -> list[int]:
    ds = [1]
    for p, e in fac.items():
        ds = [d * p**k for d in ds for k in range(e + 1)]
    return ds


def count_exact(P: int, A: int) -> list[tuple[int, int, int]]:
    """All integer triangles with perimeter P (even) and area A: tangent lengths x <= y <= z, x+y+z = S,
    xyz = A^2/S, enumerated over the divisors x of A^2/S."""
    S = P // 2
    assert P % 2 == 0 and (A * A) % S == 0
    Q = A * A // S
    fac: dict[int, int] = {}
    for q in (P, A):
        for p, e in factor(q).items():
            fac[p] = fac.get(p, 0)
    # factor Q through its prime support
    for p in list(fac):
        e, t = 0, Q
        while t % p == 0:
            t //= p
            e += 1
        fac[p] = e
    t = Q
    for p, e in fac.items():
        t //= p**e
    assert t == 1, "prime support of Q not covered"
    found = []
    for x in divisors(fac):
        if 3 * x > S:
            continue
        r, prod = S - x, Q // x
        disc = r * r - 4 * prod
        if disc < 0:
            continue
        w = isqrt(disc)
        if w * w != disc or (r - w) % 2:
            continue
        y, z = (r - w) // 2, (r + w) // 2
        if y >= x:
            found.append(tuple(sorted((S - x, S - y, S - z))))
    return sorted(set(found))


def brute(P: int) -> list[tuple[int, int, int]]:
    """All integer triangles with perimeter P and area P^2/24, by 16 A^2 = P(P-2a)(P-2b)(P-2c)."""
    target = 16 * Fr(P * P, 24) ** 2
    out = []
    for a in range(1, P // 3 + 1):
        for b in range(a, (P - a) // 2 + 1):
            c = P - a - b
            if c < b or a + b <= c:
                continue
            if P * (P - 2 * a) * (P - 2 * b) * (P - 2 * c) == target:
                out.append((a, b, c))
    return out


def main() -> None:
    M = 31
    G = norm((3, 2, 1))
    assert F(G) == 0
    mult: list[Point] = [O, G]
    for _ in range(2, M + 1):
        mult.append(add(mult[-1], G))
    assert all(F(p) == 0 for p in mult)
    # Lemma 3: positive exactly for odd m
    for m in range(1, M + 1):
        assert positive(mult[m]) == (m % 2 == 1), f"positivity at m = {m}"
    print(f"mG is positive exactly for odd m (m <= {M})")
    odd = list(range(1, M + 1, 2))
    pi = {m: least_perimeter(mult[m]) for m in odd}
    for m in odd:
        s = abs(sum(mult[m]))
        assert pi[m] == 2 * s and s % 6 == 0, f"least perimeter at m = {m}"
        assert (pi[m] // 12) % 2 == 1, f"pi_{m}/12 even"
    print("least perimeter pi_m = 2|x+y+z| = 12 t_m with t_m odd, for odd m <=", M)
    # divisibility
    for m in odd:
        for n in odd:
            assert (pi[n] % pi[m] == 0) == (n % m == 0), (
                f"pi_{m} | pi_{n} <=> {m} | {n}"
            )
            assert gcd(pi[m], pi[n]) == pi[gcd(m, n)], f"strong divisibility {m} {n}"
    print("pi_m | pi_n <=> m | n and gcd(pi_m, pi_n) = pi_gcd for odd m, n <=", M)
    # theorem by exact count
    for n in range(1, 10, 2):
        P = pi[n]
        A = P * P // 24
        tri = count_exact(P, A)
        want = sorted(
            tuple(int(v * P) for v in unit_sides(mult[m])) for m in odd if n % m == 0
        )
        assert tri == want, f"n = {n}: {tri} vs {want}"
        tau = sum(1 for d in range(1, n + 1) if n % d == 0)
        assert len(tri) == tau
        print(
            f"n = {n}: H(pi_n, pi_n^2/24) = {len(tri)} = tau(n); perimeter has {len(str(P))} digits"
        )
    # brute force for small perimeters
    for P in range(2, 2401, 2):
        bt = brute(P)
        ours = sorted(
            tuple(int(v * P) for v in unit_sides(mult[m]))
            for m in odd
            if P % pi[m] == 0
        )
        assert bt == ours, f"P = {P}: {bt} vs {ours}"
    print("brute force agrees for every even P <= 2400")
    for j in range(11):
        P = 12 * 2**j
        assert count_exact(P, P * P // 24) == [(3 * 2**j, 4 * 2**j, 5 * 2**j)], (
            f"k = 1 at j = {j}"
        )
    print("H(12*2^j, 6*4^j) = 1 for j <= 10")
    # odd perimeters: 16 A^2 = P(P-2a)(P-2b)(P-2c) is never a square
    for P in range(3, 402, 2):
        for a in range(1, P // 3 + 1):
            for b in range(a, (P - a) // 2 + 1):
                c = P - a - b
                if c < b or a + b <= c:
                    continue
                v = P * (P - 2 * a) * (P - 2 * b) * (P - 2 * c)
                assert v % 4 == 3 and isqrt(v) ** 2 != v, (
                    f"odd perimeter {P}: {(a, b, c)}"
                )
    print(
        "every triangle with odd perimeter <= 401 has 16A^2 = 3 mod 4, so irrational area"
    )
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        print(f"FAIL: {e}")
        sys.exit(1)
    except Exception as e:  # noqa: BLE001
        print(f"ERROR: {type(e).__name__}: {e}")
        sys.exit(2)
