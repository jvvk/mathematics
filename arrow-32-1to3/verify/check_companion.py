"""Assert the companion theorem: (12;3->3) ~ (23;1->1), refined by fixed point, via
sum_{j,N} A_{j,N} z^j/j! y^N = e^{-z}/(1 - y - z) for both families (j = n - m, N = m - 1 for (12;3->3) with
largest pi-hat fixed point m; j = m' - 1, N = n - m' for (23;1->1) with smallest fixed point m')."""

import sys

if not __debug__:
    sys.exit("run without -O: the checks are assert statements")
from itertools import permutations
from math import comb, factorial

from sympy import exp, symbols

sys.path.insert(0, sys.argv[1])
from check_all import hat

BRUTE_N, GF_N = 7, 9


def fixed_points(p):
    f = hat(p)
    return [v for v in p if f[v] == v]


def avoids(p, nu, b, c):
    from itertools import combinations

    pos, f = {v: i for i, v in enumerate(p)}, hat(p)
    return not any(
        pos[X[nu[0] - 1]] < pos[X[nu[1] - 1]] and f[X[b - 1]] == X[c - 1]
        for X in combinations(range(1, len(p) + 1), 3)
    )


def d(n):
    return sum((-1) ** k * factorial(n) // factorial(k) for k in range(n + 1))


def closed(j, N):  # j! [z^j] e^{-z} (1 - z)^{-(N+1)}
    return sum(
        (-1) ** i * comb(j, i) * factorial(N + j - i) // factorial(N)
        for i in range(j + 1)
    )


def A(n, m):  # Zhou-Yu Thm 3.1 summand
    return sum(comb(n - m, k) * comb(m + k - 1, n - m) * d(k) for k in range(n - m + 1))


def B(n, m):  # Zhou-Yu Thm 5.5 summand (m = n gives d_{n-1})
    if m == n:
        return d(n - 1)
    return sum(
        comb(m - 1, r) * comb(n - m + r - 1, r) * factorial(r) * d(m - 1 - r)
        for r in range(m)
    )


def main():
    # brute force, refined by the largest / smallest fixed point of pi-hat
    for n in range(1, BRUTE_N + 1):
        P = list(permutations(range(1, n + 1)))
        a = [0] * (n + 1)
        b = [0] * (n + 1)
        for p in P:
            fp = fixed_points(p)
            if avoids(p, (1, 2), 3, 3):
                a[max(fp) if fp else 0] += 1
            if avoids(p, (2, 3), 1, 1):
                b[min(fp) if fp else 0] += 1
        assert a[0] == b[0] == d(n), ("no fixed point", n)
        for m in range(1, n + 1):
            assert a[m] == A(n, m) == closed(n - m, m - 1), ("(12;3->3)", n, m)
            assert b[n + 1 - m] == B(n, n + 1 - m) == closed(n - m, m - 1), (
                "(23;1->1)",
                n,
                m,
            )
    # the generating function itself
    z, y = symbols("z y")
    # bivariate Taylor coefficient of e^{-z}/(1 - y - z) at z^j y^N, by differentiation at 0
    G = exp(-z) / (1 - y - z)
    for j in range(GF_N):
        for N in range(GF_N):
            c = G.diff(z, j).diff(y, N).subs({z: 0, y: 0}) / factorial(N)
            assert c == closed(j, N), (j, N, c)
            assert A(N + j + 1, N + 1) == closed(j, N) == B(N + j + 1, j + 1)
    print("COMPANION CHECKS PASS")


if __name__ == "__main__":
    main()
