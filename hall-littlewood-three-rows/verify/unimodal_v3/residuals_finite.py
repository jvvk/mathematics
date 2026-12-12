"""Finite part of Proposition 7.7 (unimodality of the hook residuals below degree 240), exact integer arithmetic.

    python3 residuals_finite.py [LIMIT]        (default LIMIT = 239; a full run takes a few minutes)

At q = 1 + t it checks
  * every F_{u,M,m} of Proposition 7.5(a), equation (21), with u, k >= 1, M >= 2, m >= 1, M + m = u + k + 1 and D = uk + T_u <= LIMIT,
  * every G_{u,k} = sum_i t^i [u+k-i; u] with u >= 2, k >= 1 and D = uk <= LIMIT,
for: degree exactly D, all D + 1 coefficients positive, constant term C(u+k, u), top coefficient 1, unimodal.
It also checks the closed form used in the reduction, [t^r] G_{1,k} = C(k+2, r+1) - 1, for 1 <= k <= LIMIT.
It prints the SHA-256 digest of the coefficient rows with u, k >= 2, in the order used by codex_finite.py, so the
two implementations can be compared row for row.

Every run is fresh (no checkpoint files). Exit status 0 only if every check passes and the case counts equal the
counts computed from their closed-form ranges (and, for LIMIT = 239, the counts stated in the paper).
"""

from __future__ import annotations

import sys
from functools import lru_cache
from hashlib import sha256
from math import comb

from flint import fmpz_poly

LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 239
PAPER_COUNTS = {"F": 45_762, "G": 1_104}  # Section 7, finite computation, LIMIT = 239
# SHA-256 of the u,k >= 2 rows at LIMIT = 239, on which this script and codex_finite.py (written independently)
# agree; any change to the polynomials changes it.
DIGEST_239 = "c88a5747aa9839bd23863d230d2d4a6c2b220e9e4eae2bd8b6909d50c78c58ef"

t = fmpz_poly([0, 1])
q = fmpz_poly([1, 1])
ONE = fmpz_poly([1])
ZERO = fmpz_poly([0])


@lru_cache(None)
def qpow(i: int) -> fmpz_poly:
    return q**i


@lru_cache(None)
def gauss(u: int, v: int) -> fmpz_poly:
    """[u+v; u] at q = 1+t, by q-Pascal: [u+v;u] = [u+v-1;u] + q^v [u+v-1;u-1]."""
    if u < 0 or v < 0:
        return ZERO
    if u == 0 or v == 0:
        return ONE
    return gauss(u, v - 1) + qpow(v) * gauss(u - 1, v)


@lru_cache(None)
def block(M: int, a: int) -> fmpz_poly:
    """prod_{i=M}^{M+a-1} (q^i - t)."""
    return ONE if a == 0 else block(M, a - 1) * (qpow(M + a - 1) - t)


def T(j: int) -> int:
    return j * (j + 1) // 2


def F_poly(u: int, M: int, m: int) -> fmpz_poly:
    out = ZERO
    for v in range(M):
        a = u - v
        if 0 <= a <= m:
            out += qpow(T(v)) * gauss(v, M - 1 - v) * gauss(a, m - a) * block(M, a)
    return out


def G_poly(u: int, k: int) -> fmpz_poly:
    out = ZERO
    for i in range(k + 1):
        out += t**i * gauss(u, k - i)
    return out


def problems(c: list[int], D: int, c0: int) -> list[str]:
    errs = []
    if len(c) != D + 1:
        errs.append(f"degree {len(c) - 1} != {D}")
        return errs
    if any(v <= 0 for v in c):
        errs.append("nonpositive coefficient")
    if c[0] != c0:
        errs.append(f"constant term {c[0]} != {c0}")
    if c[-1] != 1:
        errs.append(f"top coefficient {c[-1]} != 1")
    i = 0
    while i < D and c[i] <= c[i + 1]:
        i += 1
    while i < D and c[i] >= c[i + 1]:
        i += 1
    if i != D:
        errs.append(f"not unimodal at r={i}")
    return errs


def main() -> int:
    digest = sha256()
    failures: list[tuple] = []
    nF = nG = nG1 = 0
    nF2 = nG2 = 0  # u, k >= 2
    for u in range(1, LIMIT + 1):
        for k in range(1, LIMIT + 1):
            L = u + k
            D_F = u * k + T(u)
            col_ok = u >= 2 and u * k <= LIMIT
            if not col_ok and D_F > LIMIT:
                if u * k > LIMIT:
                    break
                continue
            rows_here = []
            if col_ok:
                c = [int(x) for x in G_poly(u, k).coeffs()]
                nG += 1
                for e in problems(c, u * k, comb(L, u)):
                    failures.append(("G", u, k, e))
                if k >= 2:
                    rows_here.append(c)
                    nG2 += 1
            if D_F <= LIMIT:
                for M in range(2, L + 1):
                    m = L + 1 - M
                    c = [int(x) for x in F_poly(u, M, m).coeffs()]
                    nF += 1
                    for e in problems(c, D_F, comb(L, u)):
                        failures.append(("F", u, k, M, e))
                    if u >= 2 and k >= 2:
                        rows_here.append(c)
                        nF2 += 1
            if u >= 2 and k >= 2:
                for row in rows_here:
                    digest.update((str(tuple(row)) + "\n").encode())
    for k in range(1, LIMIT + 1):
        c = [int(x) for x in G_poly(1, k).coeffs()]
        nG1 += 1
        if c != [comb(k + 2, r + 1) - 1 for r in range(k + 1)]:
            failures.append(("G1 closed form", k))

    expF = sum(
        u + k - 1
        for u in range(1, LIMIT + 1)
        for k in range(1, LIMIT + 1)
        if u * k + T(u) <= LIMIT
    )
    expG = sum(LIMIT // u for u in range(2, LIMIT + 1))
    if (nF, nG) != (expF, expG):
        failures.append(("coverage", nF, nG, expF, expG))
    if LIMIT == 239 and digest.hexdigest() != DIGEST_239:
        failures.append(("digest", digest.hexdigest()))
    if LIMIT == 239 and (nF, nG) != (PAPER_COUNTS["F"], PAPER_COUNTS["G"]):
        failures.append(("paper counts", nF, nG, PAPER_COUNTS))

    print(f"LIMIT {LIMIT}: F cases {nF}, G cases {nG}, G_(1,k) closed forms {nG1}")
    print(f"u,k >= 2 subset (compare codex_finite.py): column {nG2}, noncolumn {nF2}")
    print(f"digest {digest.hexdigest()}")
    if failures:
        for f in failures[:20]:
            print("FAIL", f)
        print(f"VALIDATION FAILED: {len(failures)} failures")
        return 1
    print("ALL PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
