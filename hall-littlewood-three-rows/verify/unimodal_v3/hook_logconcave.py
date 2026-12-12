"""Remark 7.11: every hook coefficient b_{lambda,mu}(t+1,t) with n <= NMAX is log-concave (default NMAX = 30).

    python3 hook_logconcave.py [NMAX]

Evaluates Proposition 7.5 at q = 1+t for every hook lambda = (n-k, 1^k), 0 <= k <= n-2, and every mu |- n
(b_{(1^n),mu} = delta is trivially log-concave), and checks that each nonzero coefficient sequence is positive on
an interval with no internal zeros and satisfies c_r^2 >= c_{r-1} c_{r+1}. The formula depends on mu only through
(ell(mu), mu'_2, sum_{i>=3} C(mu'_i, 2)), so each value is computed once per key. Exit status 0 only if every
coefficient is log-concave.
"""

from __future__ import annotations

import sys
from functools import lru_cache
from math import comb

from flint import fmpz_poly

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 30

t = fmpz_poly([0, 1])
q = fmpz_poly([1, 1])
ONE = fmpz_poly([1])
ZERO = fmpz_poly([0])


@lru_cache(None)
def gauss(u: int, v: int) -> fmpz_poly:
    if u < 0 or v < 0:
        return ZERO
    if u == 0 or v == 0:
        return ONE
    return gauss(u, v - 1) + q**v * gauss(u - 1, v)


@lru_cache(None)
def Pi(j: int) -> fmpz_poly:
    return ONE if j == 0 else Pi(j - 1) * (q**j - t)


def T(j: int) -> int:
    return j * (j + 1) // 2


@lru_cache(None)
def b_hook(k: int, ell: int, M: int, e3: int) -> fmpz_poly:
    m = ell - M
    u = ell - 1 - k
    if u < 0:
        return ZERO
    if M == 0:
        return Pi(u) * sum((t**i * gauss(u, k - i) for i in range(k + 1)), ZERO)
    F = ZERO
    for v in range(M):
        a = u - v
        if 0 <= a <= m:
            blk = ONE
            for i in range(M, M + a):
                blk *= q**i - t
            F += q ** T(v) * gauss(v, M - 1 - v) * gauss(a, m - a) * blk
    return q**e3 * Pi(M - 1) * F


def partitions(n: int, mx: int | None = None):
    mx = n if mx is None else mx
    if n == 0:
        yield ()
        return
    for first in range(min(n, mx), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def logconcave(c: list[int]) -> bool:
    while c and c[0] == 0:
        c = c[1:]
    if not c or any(v <= 0 for v in c):
        return False
    return all(c[r] * c[r] >= c[r - 1] * c[r + 1] for r in range(1, len(c) - 1))


def main() -> int:
    pairs = bad = 0
    for n in range(2, NMAX + 1):
        keys: dict[tuple[int, int, int], int] = {}
        for mu in partitions(n):
            conj = [sum(1 for v in mu if v > i) for i in range(mu[0])] + [0, 0]
            key = (len(mu), conj[1], sum(comb(c, 2) for c in conj[2:]))
            keys[key] = keys.get(key, 0) + 1
        for k in range(n - 1):
            for key, mult in keys.items():
                c = [int(v) for v in b_hook(k, *key).coeffs()]
                if not c:
                    continue
                pairs += mult
                if not logconcave(c):
                    bad += mult
                    print("NOT LOG-CONCAVE", n, (n - k, k), key, c[:8])
        print(f"n={n}: nonzero hook pairs so far {pairs}, failures {bad}", flush=True)
    print(
        f"n <= {NMAX}: {pairs} nonzero hook coefficients (lambda_1 >= 2), not log-concave: {bad}"
    )
    if bad:
        print("VALIDATION FAILED")
        return 1
    print("ALL PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
