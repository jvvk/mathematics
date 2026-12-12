"""Proposition 7.5 (the hook formula) against the exact data of verify/compute/data.

    python3 hook_formula.py [DATA_DIR] [NMAX]       (defaults: verify/compute/data, located relative to this script, and 15)

For every n <= NMAX, every hook lambda = (n-k, 1^k) with n - k >= 2 (0 <= k <= n-2) and every mu |- n, it evaluates
the right side of Proposition 7.5 at q = 1+t (zero when u < 0) and compares it with the stored b_{lambda,mu}(t+1,t),
zero coefficients included. Gaussian polynomials are computed here by exact division, independently of the q-Pascal
recursion used in residuals_finite.py. Exit status 0 only if every pair agrees and, for NMAX = 15, the number of
pairs is the 7,806 stated in the paper.
"""

from __future__ import annotations

import json
import os
import sys
from math import comb

from flint import fmpz_poly

DATA = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "compute", "data")
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 15
PAPER_PAIRS = 7_806

t = fmpz_poly([0, 1])
q = fmpz_poly([1, 1])
ONE = fmpz_poly([1])
ZERO = fmpz_poly([0])


def gauss(u: int, v: int) -> fmpz_poly:
    """[u+v; u] at q = 1+t, as a quotient of products."""
    if u < 0 or v < 0:
        return ZERO
    num, den = ONE, ONE
    for i in range(1, u + 1):
        num *= q ** (v + i) - 1
        den *= q**i - 1
    quo, rem = divmod(num, den)
    if rem != 0:
        raise ArithmeticError("Gaussian division not exact")
    return quo


def Pi(j: int) -> fmpz_poly:
    out = ONE
    for i in range(1, j + 1):
        out *= q**i - t
    return out


def T(j: int) -> int:
    return j * (j + 1) // 2


def conj(p: tuple[int, ...]) -> list[int]:
    return [sum(1 for v in p if v > i) for i in range(p[0])]


def predict(k: int, mu: tuple[int, ...]) -> fmpz_poly:
    ell = len(mu)
    c = conj(mu) + [0, 0]
    M = c[1]
    m = ell - M
    u = ell - 1 - k
    if u < 0:
        return ZERO
    if M == 0:  # mu = (1^n), part (b)
        G = sum((t**i * gauss(u, k - i) for i in range(k + 1)), ZERO)
        return Pi(u) * G
    F = ZERO
    for v in range(M):
        a = u - v
        if 0 <= a <= m:
            blk = ONE
            for i in range(M, M + a):
                blk *= q**i - t
            F += q ** T(v) * gauss(v, M - 1 - v) * gauss(a, m - a) * blk
    e3 = sum(comb(cj, 2) for cj in c[2:])
    return q**e3 * Pi(M - 1) * F


def main() -> int:
    total = bad = 0
    for n in range(2, NMAX + 1):
        d = json.load(open(f"{DATA}/n{n:02d}.json"))
        parts = [tuple(p) for p in d["partitions"]]
        btab = d["b_t1_t"]
        idx = {p: i for i, p in enumerate(parts)}
        ok_n = bad_n = 0
        for k in range(n - 1):
            i = idx[tuple([n - k] + [1] * k)]
            for j, mu in enumerate(parts):
                pred = [int(v) for v in predict(k, mu).coeffs()]
                stored = list(btab[i][j])
                while stored and stored[-1] == 0:
                    stored.pop()
                if pred == stored:
                    ok_n += 1
                else:
                    bad_n += 1
                    if bad_n <= 3:
                        print("MISMATCH", n, (n - k, k), mu, pred[:6], stored[:6])
        total += ok_n + bad_n
        bad += bad_n
        print(f"n={n}: hook pairs {ok_n + bad_n}, mismatches {bad_n}", flush=True)
    print(f"total pairs {total}, mismatches {bad}")
    if bad or (NMAX == 15 and total != PAPER_PAIRS):
        print("VALIDATION FAILED")
        return 1
    print("ALL PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
