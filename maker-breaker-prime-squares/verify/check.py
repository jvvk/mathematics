"""Checks for the note on Maker-Breaker games with unit fractions. Standard library only, exact arithmetic.

    python3 -I check.py             the line for p = 43, the family p = 82 mod 143, the search for p <= 43
Exit code 0 only if every check passes. No proof depends on this program.
"""
import sys
from fractions import Fraction


def need(ok, message):
    if not ok:
        sys.exit("FAILED: " + message)


def solution(k, copies):
    """copies: {number: how often}. k terms with reciprocal sum 1, so y = 1."""
    need(all(c > 0 for c in copies.values()) and sum(copies.values()) == k, "k terms")
    need(sum(Fraction(c, x) for x, c in copies.items()) == 1, "reciprocals sum to 1")


def line(p, a, threats):
    """Maker: 1, N, a, b1 or b2. Breaker is forced to answer k, then p(p-1)."""
    N, k = p * p, p * p - 1
    q = p * (p - 1)
    solution(k, {k: k})
    solution(k, {q: p - 1, N: k - p + 1})
    for b, x, y in threats:
        solution(k, {b: x, a: y, N: k - x - y})
    numbers = {1, k, N, q, a, *(b for b, _, _ in threats)}
    need(len(threats) == 2 and len(numbers) == 7 and all(1 <= c <= N for c in numbers), "seven different numbers")


def prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def double_threats(p):
    """All a < N - 1 completed by two different b through x(N-b)/b + y(N-a)/a = 1 with x, y >= 1."""
    N, q = p * p, p * (p - 1)
    partners = {}
    for b in range(2, N - 1):
        if b == q:
            continue
        x = 1
        while x * (N - b) < b:
            u = b - x * (N - b)                               # y(N-a)/a = u/b, so a = y N b / (u + y b)
            for y in range(1, N):
                num, den = y * N * b, u + y * b
                if num > (N - 2) * den:
                    break
                if num % den == 0 and num // den not in (b, q):
                    partners.setdefault(num // den, set()).add(b)
            x += 1
    return {a: sorted(bs) for a, bs in partners.items() if len(bs) > 1}


if __name__ == "__main__":
    line(43, 1846, [(1118, 1, 213), (1677, 3, 426)])
    print("p = 43: line correct")
    primes = []
    for p in range(82, 60000, 143):
        a = p * p - 3
        line(p, a, [(p * (p - 4), (p - 4) // 13, 3 * a // 13), (p * (p - 5), (p - 5) // 11, 2 * a // 11)])
        if prime(p):
            primes.append(p)
    need(primes[0] == 797, "first prime of the family")
    print("family p = 82 mod 143: line correct for all p < 60000; first primes", primes[:5])
    for p in filter(prime, range(3, 42)):
        need(not double_threats(p), f"no double threat for p = {p}")
    print("p < 43: no double threat of this kind")
    found = double_threats(43)
    need(1846 in found and {1118, 1677} <= set(found[1846]), "p = 43 found by the search")
    print("p = 43:", found)
