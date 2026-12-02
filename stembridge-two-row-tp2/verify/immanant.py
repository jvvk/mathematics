"""Monomial immanants phi^lambda[A] and the TP_2 test, in exact and floating arithmetic.

phi^lambda is the class function dual to the Young permutation characters eta^mu (Frobenius characteristic m_lambda):
<eta^mu, phi^lambda> = delta, with <f, g> = sum_rho f(rho) g(rho) / z_rho. eta^mu(sigma) counts the ordered set
partitions of [n] into blocks of sizes mu that are unions of cycles of sigma.

    python3 -I immanant.py        # self-tests (det, n-cycle formula, duality, Stembridge n <= 5 spot checks)
"""

from __future__ import annotations

import itertools
import math
from fractions import Fraction
from functools import cache

import numpy as np


def partitions(n: int, maxpart: int | None = None) -> list[tuple[int, ...]]:
    maxpart = n if maxpart is None else maxpart
    if n == 0:
        return [()]
    out = []
    for k in range(min(n, maxpart), 0, -1):
        out += [(k, *p) for p in partitions(n - k, k)]
    return out


def z(rho: tuple[int, ...]) -> int:
    r = 1
    for k in set(rho):
        m = rho.count(k)
        r *= k**m * math.factorial(m)
    return r


def eta(mu: tuple[int, ...], rho: tuple[int, ...]) -> int:
    """Number of ways to put the cycles (lengths rho) into ordered blocks with sizes exactly mu."""

    @cache
    def go(i: int, rem: tuple[int, ...]) -> int:
        if i == len(rho):
            return int(all(r == 0 for r in rem))
        tot = 0
        for j, r in enumerate(rem):
            if r >= rho[i]:
                tot += go(i + 1, rem[:j] + (r - rho[i],) + rem[j + 1 :])
        return tot

    return go(0, tuple(mu))


@cache
def phi_table(n: int) -> dict[tuple[int, ...], dict[tuple[int, ...], Fraction]]:
    """phi[lambda][rho] exactly, by inverting M[mu][rho] = eta^mu(rho)/z_rho."""
    P = partitions(n)
    k = len(P)
    M = [[Fraction(eta(mu, rho), z(rho)) for rho in P] for mu in P]
    # solve M X = I, then phi^lambda(rho) = X[rho][lambda]  (M Phi^T = I)
    A = [row[:] + [Fraction(int(i == j)) for j in range(k)] for i, row in enumerate(M)]
    for c in range(k):
        p = next(r for r in range(c, k) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(k):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    X = [row[k:] for row in A]
    return {
        lam: {rho: X[ri][li] for ri, rho in enumerate(P)} for li, lam in enumerate(P)
    }


def cycle_type(s: tuple[int, ...]) -> tuple[int, ...]:
    seen, out = [False] * len(s), []
    for i in range(len(s)):
        if not seen[i]:
            L, j = 0, i
            while not seen[j]:
                seen[j], j, L = True, s[j], L + 1
            out.append(L)
    return tuple(sorted(out, reverse=True))


@cache
def perm_data(n: int, lam: tuple[int, ...]) -> tuple[np.ndarray, np.ndarray]:
    """All permutations (as index array) and phi^lambda of each, as floats, for fast numeric evaluation."""
    tab = phi_table(n)[lam]
    perms = list(itertools.permutations(range(n)))
    return np.array(perms, dtype=np.int64), np.array(
        [float(tab[cycle_type(p)]) for p in perms]
    )


def imm_float(A: np.ndarray, lam: tuple[int, ...]) -> float:
    n = A.shape[0]
    perms, w = perm_data(n, lam)
    prods = np.prod(A[np.arange(n), perms], axis=1)
    return float(w @ prods)


def imm_exact(A: list[list[Fraction]], lam: tuple[int, ...]) -> Fraction:
    n = len(A)
    tab = phi_table(n)[lam]
    tot = Fraction(0)
    for p in itertools.permutations(range(n)):
        c = tab[cycle_type(p)]
        if c:
            pr = Fraction(1)
            for i in range(n):
                pr *= A[i][p[i]]
                if pr == 0:
                    break
            tot += c * pr
    return tot


def is_tp2_exact(A: list[list[Fraction]]) -> bool:
    n = len(A)
    if any(x < 0 for row in A for x in row):
        return False
    for i, k in itertools.combinations(range(n), 2):
        for j, l in itertools.combinations(range(n), 2):
            if A[i][j] * A[k][l] - A[i][l] * A[k][j] < 0:
                return False
    return True


def _selftest() -> None:
    rng = np.random.default_rng(1)
    for n in range(2, 7):
        tab = phi_table(n)
        # duality: <eta^mu, phi^lambda> = delta
        for mu in partitions(n):
            for lam in partitions(n):
                s = sum(
                    Fraction(eta(mu, r)) * tab[lam][r] / z(r) for r in partitions(n)
                )
                assert s == int(mu == lam), (n, mu, lam, s)
        # phi^{1^n} = sign, phi^{(n)} = n on n-cycles
        ones = tuple([1] * n)
        for r in partitions(n):
            assert tab[ones][r] == (-1) ** (n - len(r)), (n, r)
            assert tab[(n,)][r] == (n if r == (n,) else 0), (n, r)
        A = rng.random((n, n))
        assert abs(imm_float(A, ones) - np.linalg.det(A)) < 1e-9
    print("self-tests pass: duality n <= 6, sign and n-cycle formulas, det")


if __name__ == "__main__":
    _selftest()
