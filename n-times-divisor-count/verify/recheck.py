#!/usr/bin/env python3
"""Independent checks for "Primitive solutions of m d(m) = n d(n) and symmetric primes" (Guy B12, k = 0).

Shares no code with the route's verify.py. Standard library only. Prints ALL CHECKS PASSED on success; refuses to run under python -O.
 1. All solutions with n <= N by a divisor sieve; P1 and P2 primitivity tested on every common divisor g > 1.
    The P2-primitive pairs, ordered by the common value, must begin with the first 20 rows of OEIS A338385.
    (20000, 25000): g = 50 is the only common divisor g > 1 reducing it to a solution; P2- but not P1-primitive.
 2. Lemma 3 (classification): for primes p < q <= QMAX, every x with 1 <= x < p is tried in
    p(x+1)y = qx(y+1); a solution exists iff (q-p) | (p-1), and then x = (p-1)/(q-p), y = qx.
 3. Proposition 4 (primitivity of the explicit pair) for every such pair with q <= QPRIM, over all g = p^i q^j.
 4. The explicit pairs for (p, q) = (2, 3), (3, 5) are the integers (18, 27), (1875, 3125), checked by trial division.
 5. Heath-Brown's sets (cited in the paper; Lean coeffSet): the lcm construction, sizes 1..7, b - a | a.
"""
import sys
from math import gcd

if not __debug__:
    sys.exit("recheck.py relies on assert: run it without -O")

N = 300_000
QMAX = 3_000
QPRIM = 300

def divisor_counts(n: int) -> list[int]:
    d = [0] * (n + 1)
    for i in range(1, n + 1):
        for j in range(i, n + 1, i):
            d[j] += 1
    return d

def primes_upto(n: int) -> list[int]:
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]

def d_trial(n: int) -> int:
    return sum(1 for k in range(1, n + 1) if n % k == 0)

def check_solutions() -> None:
    d = divisor_counts(N)
    groups: dict[int, list[int]] = {}
    for n in range(1, N + 1):
        groups.setdefault(n * d[n], []).append(n)
    sols = [(m, n) for v in groups.values() if len(v) > 1 for i, m in enumerate(v) for n in v[i + 1:]]
    def is_sol(a: int, b: int) -> bool: return a * d[a] == b * d[b]
    p1, p2 = [], []
    for m, n in sols:
        g0 = gcd(m, n)
        divs = [g for g in range(2, g0 + 1) if g0 % g == 0]
        bad1 = any(is_sol(m // g, n // g) for g in divs)
        bad2 = any(is_sol(m // g, n // g) and m * d[m] == g * d[g] * (m // g) * d[m // g] for g in divs)
        if not bad1: p1.append((m, n))
        if not bad2: p2.append((m, n))
    assert set(p1) <= set(p2), "P1 must imply P2"
    print(f"n <= {N}: {len(sols)} solution pairs, {len(p1)} P1-primitive, {len(p2)} P2-primitive")
    assert (len(sols), len(p1), len(p2)) == (10156, 38, 46), "counts stated in the paper"
    # OEIS A338385 (rows ordered by the common value A338384), first 20 rows
    a338385 = [18, 27, 24, 32, 56, 64, 192, 224, 400, 500, 360, 432, 540, 648, 972, 2187, 1875, 3125, 1458, 1701,
               1296, 1350, 2160, 2400, 5120, 5632, 2880, 3024, 3840, 4608, 4032, 4704, 3780, 5184, 10240, 16384,
               8448, 9216, 20000, 25000]
    ours = [x for m, n in sorted(p2, key=lambda t: (t[0] * d[t[0]], t[0])) for x in (m, n)][:len(a338385)]
    assert ours == a338385, (ours, a338385)
    print("P2-primitive pairs ordered by value match OEIS A338385 (first 20 rows)")
    assert (18, 27) in p1 and (1875, 3125) in p1
    m, n = 20000, 25000
    reducing = [g for g in range(2, gcd(m, n) + 1) if m % g == 0 and n % g == 0 and is_sol(m // g, n // g)]
    assert reducing == [50] and d[m] == 30 and d[50] * d[400] == 90, reducing
    assert (m, n) in p2 and (m, n) not in p1
    print("(20000, 25000): only g = 50 reduces it; d(20000) = 30 != 90 = d(50) d(400); P2 but not P1")

def check_classification() -> int:
    P = primes_upto(QMAX); ok = 0
    for i, p in enumerate(P):
        for q in P[i + 1:]:
            found = [(x, (q * x) // (p - (q - p) * x)) for x in range(1, p)
                     if p - (q - p) * x > 0 and (q * x) % (p - (q - p) * x) == 0]
            # found: x with an integer y from (p - hx) y = qx; confirm against the original equation
            found = [(x, y) for x, y in found if p * (x + 1) * y == q * x * (y + 1)]
            predicted = [((p - 1) // (q - p), q * (p - 1) // (q - p))] if (p - 1) % (q - p) == 0 else []
            assert found == predicted, (p, q, found, predicted)
            ok += bool(predicted)
    print(f"Lemma 3: all prime pairs p < q <= {QMAX} agree; {ok} admissible ratios")
    return ok

def check_primitivity() -> None:
    P = primes_upto(QPRIM); count = 0
    for i, p in enumerate(P):
        for q in P[i + 1:]:
            if (p - 1) % (q - p): continue
            x = (p - 1) // (q - p); y = q * x
            for a in range(1, x + 1):          # exponents of p, q in m/g: a = x - i, b = y - j
                for b in range(1, y + 1):
                    if (a, b) == (x, y): continue
                    assert p * (a + 1) * b != q * a * (b + 1), (p, q, a, b)
            count += 1
    print(f"Proposition 4: {count} explicit pairs with q <= {QPRIM} primitive over every g = p^i q^j")

def check_small_integers() -> None:
    for p, q, m, n in ((2, 3, 18, 27), (3, 5, 1875, 3125)):
        x = (p - 1) // (q - p)
        assert m == p ** x * q ** (q * x - 1) and n == p ** (x - 1) * q ** (q * x)
        assert m * d_trial(m) == n * d_trial(n)
    print("explicit pairs (18, 27) and (1875, 3125) confirmed by trial division")

def check_coefficient_sets() -> None:
    A: list[int] = []
    for k in range(1, 8):
        M = 1
        for a in A: M = M * a // gcd(M, a)
        A = sorted([M] + [a + M for a in A])
        assert len(A) == k and all(a > 0 for a in A)
        assert all((b - a) and a % (b - a) == 0 for i, a in enumerate(A) for b in A[i + 1:])
        if k == 4: assert A == [12, 14, 15, 16], A
    print("Heath-Brown sets of sizes 1..7 satisfy b - a | a; size 4 is {12, 14, 15, 16}")

if __name__ == "__main__":
    check_solutions(); check_classification(); check_primitivity(); check_small_integers(); check_coefficient_sets()
    print("ALL CHECKS PASSED")
