"""Supporting tests for Theorem 7.2 and Lemma 7.4 (the proofs are in the paper; these are falsification tests).

    python3 circle_tests.py [SEED]

1. Theorem 7.2 on random products of cyclotomic polynomials Phi_d (2 <= d <= 120) with nonnegative coefficients,
   and on random products of q^2 - c q + 1 (|c| < 2, rational) times optionally 1 + q with nonnegative
   coefficients: W(1+t) must be log-concave. Exact arithmetic.
2. Lemma 7.4, coefficient structure: Delta_r(gamma) = A_r^2 - A_{r-1} A_{r+1} for (1 + t + gamma t^2)^m, as a
   polynomial in gamma, has nonnegative coefficients except [gamma^r] = -C(m,j)C(m,j+1) for odd r = 2j+1, where
   [gamma^{r-1}] = (m+1)/2 C(m,j)C(m,j+1); all m <= 60, 1 <= r <= m.
3. Lemma 7.4, threshold: for gamma = j/8 up to (m+1)/2 + 1, and gamma = (m+1)/2 + 1/1000, (1 + t + gamma t^2)^m
   is log-concave exactly when gamma <= (m+1)/2; all m <= 30.
Exit status 0 only if every test passes.
"""

from __future__ import annotations

import random
import sys
from fractions import Fraction as Fr
from math import comb

from sympy import Symbol, cyclotomic_poly

SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 1


def mul(a: list, b: list) -> list:
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def shift(P: list) -> list:
    """Coefficients of P(1+t) from those of P(q), low degree first."""
    return [sum(P[j] * comb(j, i) for j in range(i, len(P))) for i in range(len(P))]


def logconcave(c: list) -> bool:
    return all(v > 0 for v in c) and all(
        c[i] * c[i] >= c[i - 1] * c[i + 1] for i in range(1, len(c) - 1)
    )


def main() -> int:
    fails: list[str] = []
    rng = random.Random(SEED)
    qs = Symbol("q")
    CY = {
        d: [int(c) for c in reversed(cyclotomic_poly(d, qs).as_poly().all_coeffs())]
        for d in range(2, 121)
    }

    n1 = 0
    for _ in range(4000):
        W = [1]
        for d in [rng.randrange(2, 121) for _ in range(rng.randint(1, 6))]:
            W = mul(W, CY[d])
        if min(W) < 0:
            continue
        n1 += 1
        if not logconcave(shift(W)):
            fails.append(f"cyclotomic counterexample {W[:6]}")
            break
    n2 = 0
    for _ in range(6000):
        W = [Fr(1)]
        for _ in range(rng.randint(1, 6)):
            W = mul(W, [Fr(1), -Fr(rng.randint(-199, 199), 100), Fr(1)])
        if rng.random() < 0.3:
            W = mul(W, [Fr(1), Fr(1)])
        if min(W) < 0:
            continue
        n2 += 1
        if not logconcave(shift(W)):
            fails.append(f"real-angle counterexample {W[:6]}")
            break
    print(f"Theorem 7.2: cyclotomic products {n1}, real-angle products {n2}")

    def A(m: int, i: int) -> dict[int, int]:
        return {
            s: comb(m, s) * comb(m - s, i - 2 * s)
            for s in range(i // 2 + 1)
            if i - 2 * s <= m - s
        }

    def pmul(a: dict, b: dict) -> dict:
        r: dict[int, int] = {}
        for x, u in a.items():
            for y, v in b.items():
                r[x + y] = r.get(x + y, 0) + u * v
        return r

    n3 = 0
    for m in range(1, 61):
        for r in range(1, m + 1):
            P, Q = pmul(A(m, r), A(m, r)), pmul(A(m, r - 1), A(m, r + 1))
            Dr = {e: P.get(e, 0) - Q.get(e, 0) for e in set(P) | set(Q)}
            n3 += 1
            for e, v in Dr.items():
                if v < 0 and not (r % 2 == 1 and e == r):
                    fails.append(f"negative [gamma^{e}] Delta_{r}, m={m}")
            if r % 2 == 1:
                j = r // 2
                X = comb(m, j) * comb(m, j + 1)
                if Dr.get(r, 0) != -X or 2 * Dr.get(r - 1, 0) != (m + 1) * X:
                    fails.append(f"top coefficients m={m} r={r}")
    print(f"Lemma 7.4 structure: {n3} pairs (m, r)")

    n4 = 0
    for m in range(1, 31):
        half = Fr(m + 1, 2)
        for g in [Fr(j, 8) for j in range(1, 4 * (m + 1) + 9)] + [half + Fr(1, 1000)]:
            P = [Fr(1)]
            for _ in range(m):
                P = mul(P, [Fr(1), Fr(1), g])
            ok = logconcave(P)
            n4 += 1
            if g <= half and not ok:
                fails.append(f"Lemma 7.4 fails m={m} gamma={g}")
            if g > half and ok:
                fails.append(f"threshold not sharp m={m} gamma={g}")
    print(f"Lemma 7.4 threshold: {n4} pairs (m, gamma)")

    if fails:
        for f in fails[:20]:
            print("FAIL", f)
        print("VALIDATION FAILED")
        return 1
    print("ALL PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
