"""Independent recheck (J4) of the numbers stated in the paper. Shares no code with check.py.

1. W(ABCABC) = 1288/45 and W(ABCCBA) = 2567/90 by direct simulation over all profiles, 3 agents, 6 items.
   By relabelling items, agent A's ranking can be fixed to 0 > 1 > ... > 5; every welfare value is the same
   for each of A's 720 rankings, so averaging over B and C's 720^2 rankings is exact.
2. E[Z_(q)^t] = g_t(q)/g_t(m+1) for uniform order statistics: exact for t = 2 by polynomial integration,
   numeric to 1e-12 for t = 1/2 (Gamma values), all m <= 7.
"""
from fractions import Fraction
from itertools import permutations
from math import comb, gamma, factorial

ITEMS = 6
PERMS = list(permutations(range(ITEMS)))
A_RANK = tuple(range(ITEMS))


def welfare(word: str) -> Fraction:
    total = 0
    for rb in PERMS:
        for rc in PERMS:
            rank = {"A": A_RANK, "B": rb, "C": rc}
            free = set(range(ITEMS))
            for agent in word:
                order = rank[agent]
                pos = next(k for k, item in enumerate(order) if item in free)
                free.discard(order[pos])
                total += ITEMS - pos  # top of the ranking is worth 6
    return Fraction(total, len(PERMS) ** 2)


def g(t: Fraction, q: int) -> Fraction:
    v = Fraction(1)
    for j in range(1, q):
        v *= (j + t) / j
    return v


def order_stat_moment_t2(q: int, m: int) -> Fraction:
    # density m!/((q-1)!(m-q)!) z^{q-1} (1-z)^{m-q}; integrate z^2 times it exactly via binomial expansion
    c = Fraction(factorial(m), factorial(q - 1) * factorial(m - q))
    s = sum(Fraction((-1) ** k * comb(m - q, k), q + 2 + k) for k in range(m - q + 1))
    return c * s


if __name__ == "__main__":
    w1, w2 = welfare("ABCABC"), welfare("ABCCBA")
    print("W(ABCABC) =", w1, " W(ABCCBA) =", w2, " difference =", w1 - w2)
    assert w1 == Fraction(1288, 45) and w2 == Fraction(2567, 90) and w1 - w2 == Fraction(1, 10)
    for m in range(1, 8):
        for q in range(1, m + 1):
            assert order_stat_moment_t2(q, m) == g(Fraction(2), q) / g(Fraction(2), m + 1)
            t = 0.5
            lhs = gamma(q + t) * gamma(m + 1) / (gamma(q) * gamma(m + 1 + t))
            rhs = float(g(Fraction(1, 2), q) / g(Fraction(1, 2), m + 1))
            assert abs(lhs - rhs) < 1e-12
    print("order-statistic moment identity OK for t = 2 (exact) and t = 1/2 (numeric), m <= 7")
