"""Theorem 2: p_3 as an exact, rapidly convergent series with rational steps from four starting pairs.

  python3 series.py            # partial sums, error bounds, 100 digits (seconds)
  python3 series.py pslq       # integer-relation search at 300 digits (about a minute)
"""
from __future__ import annotations

import sys
from math import ceil, comb

from mpmath import catalan, clsin, gamma, log, mp, mpf, nstr, pi, pslq, sqrt, zeta

Pair = tuple[mpf, mpf]


def seeds() -> dict[tuple[int, int], Pair]:
    """(H, F) at the four starting indices."""
    t = gamma(mpf(1) / 4) ** 4 / (16 * pi)
    return {(1, 1): (t, -t / 2 + pi**2 / (8 * t)), (1, 2): (pi**2 / 4, -(pi**2) / 8),
            (2, 1): (pi**2 / 4, -(pi**2) / 8), (2, 2): (pi / 2, -pi / 3)}


def move(p: Pair, a: int, b: int) -> Pair:
    """The rule (a, b) -> (a + 2, b); swap a and b to move the other index."""
    h, f = p
    up = h + f / a
    return up, (a * f - b * up) / (a + b + 1)


def moments(top: int) -> list[mpf]:
    """r_0, ..., r_top."""
    g = seeds()
    for s in range(2, top + 6):
        for a in range(1, s):
            b = s - a
            if (a, b) not in g:
                g[a, b] = move(g[a - 2, b], a - 2, b) if a > 2 else move(g[a, b - 2], b - 2, a)

    def c(i: int, j: int) -> mpf:
        a, b = i + 1, j + 2
        (h, f), (up, fu) = g[a, b], g[a + 2, b]
        return 2 * ((up + fu / (a + 2)) * f - up * fu) / b

    return [sum(comb(n, i) * c(i, n - i) for i in range(n + 1)) for n in range(top + 1)]


def partial(r: list[mpf], n: int) -> mpf:
    d = [sum((-1) ** m * comb(k, m) * r[m] for m in range(k + 1)) for k in range(n + 1)]
    return mpf(32) / 81 * sum(comb(k + 4, 4) * d[k] / mpf(3) ** k for k in range(n + 1))


def tail(n: int) -> mpf:
    """Bound for |p_3 - partial(n)|, n >= 7."""
    return mpf(1344) * comb(n + 5, 4) / mpf(3) ** (n + 6)


def p3(digits: int) -> mpf:
    """p_3 to the given number of digits; guard digits cover the binomial cancellation (at most 4^n)."""
    n = 7
    while tail(n) > mpf(10) ** (-digits - 2):
        n += 1
    old = mp.dps
    mp.dps = 2 * digits + int(1.3 * n) + 30
    v = partial(moments(n), n)
    mp.dps = old
    return v  # keeps its digits; a unary + here would round to the caller's precision


def up(x: mpf) -> str:
    """x rounded up to two significant digits, for printing error bounds."""
    e = int(mp.floor(mp.log10(x)))
    return f"{ceil(x / mpf(10) ** (e - 1)) / 10}e{e}"


def relation_search(digits: int = 300, bound: int = 10**8) -> None:
    mp.dps = digits
    p = p3(digits)
    t = gamma(mpf(1) / 4) ** 4 / (16 * pi)
    cl = clsin(2, pi / 3)
    basis = {"p3": p, "1": mpf(1), "pi": pi, "pi^2": pi**2, "pi^3": pi**3, "pi^4": pi**4, "sqrt2": sqrt(2),
             "sqrt3": sqrt(3), "log2": log(2), "log3": log(3), "pi sqrt3": pi * sqrt(3), "pi^3 sqrt3": pi**3 * sqrt(3),
             "pi^2 log2": pi**2 * log(2), "pi^2 log3": pi**2 * log(3), "zeta3": zeta(3), "G": +catalan,
             "Cl2": cl, "sqrt3 Cl2": sqrt(3) * cl, "T^2": t**2, "pi^4/T^2": pi**4 / t**2}
    rel = pslq([+x for x in basis.values()], maxcoeff=bound + 1, maxsteps=10**6)
    print(f"{len(basis)} numbers at {digits} digits, coefficients up to {bound:.0e}: relation {rel}")
    if rel is not None:
        raise SystemExit("a relation was found: the paper says there is none")


if __name__ == "__main__":
    if sys.argv[1:] == ["pslq"]:
        relation_search()
    elif sys.argv[1:]:
        raise SystemExit("usage: series.py [pslq]")
    else:
        mp.dps = 260
        r = moments(230)
        for n in (10, 20, 40, 80):
            print(f"N = {n:3d}: {nstr(partial(r, n), 45)}   error at most {up(tail(n))}")
        print("p_3 =", nstr(partial(r, 230), 100), "(rounded; truncation error at most", up(tail(230)) + ")")
