"""Independent verifier (Claude, 2026-12-21/22) for the numerator 3..8 certificates of the paper's Section 5: every
reduced p/q with 3 <= p <= 8 is a non-code. Written from the description of the format, not from data/p3-8/audit.py.

Certificates (data/p3-8/):
  finite.txt          lines "p q x1 ... xm": A^x1 B^x2 ... = B^xm A^x(m-1) ... at lambda = p/q.
  families.jsonl.gz   lines [p, q0, M, C1, ..., Cm]: for u >= 0, q = q0 + M u, x_i(u) = sum_j C_i[j] * binom(u, j).

Checks, each done differently from Codex's code:
  F1  finite lines: exact integer matrix products; positivity; coverage of every reduced p/q, p < q <= 225.
  P1  family runs are positive integers for all u >= 0 (nonneg integer coefficients, positive constant term).
  P2  identity for all u: entries of the scaled difference are polynomials in u of degree <= D = sum max(1, d_i);
      checked at u = 0..D with x_i(u) from math.comb (not a running Pascal update).
  C1  per (p, r mod p^2): P | M, q0 = r (mod P), gcd(q0, M) = 1, 225 < q0 <= 225 + M, primes of M <= 225.
  C2  pairwise disjointness of classes (q0 mod M) by the CRT test q0 = q0' (mod gcd(M, M')); no chain assumed.
  C3  sum over classes of 1/phi(M) == 1/phi(P) exactly, and every unit r mod P present.
Exits nonzero on any failure. Usage: python3 -I verify_p3_8.py data/p3-8 [p ...] [--finite F] [--families F] (plain or .gz)
"""

import argparse
import gzip
import json
import sys
from collections import defaultdict
from fractions import Fraction
from math import comb, gcd
from pathlib import Path

LIMIT = 225


def opentext(path):
    """Open a certificate file as text, gzip-compressed if its name ends in .gz."""
    path = Path(path)
    return gzip.open(path, "rt") if path.suffix == ".gz" else open(path)


def mat_mul(X, Y):
    return (
        (X[0][0] * Y[0][0] + X[0][1] * Y[1][0], X[0][0] * Y[0][1] + X[0][1] * Y[1][1]),
        (X[1][0] * Y[0][0] + X[1][1] * Y[1][0], X[1][0] * Y[0][1] + X[1][1] * Y[1][1]),
    )


def word(runs, p, q, a_first):
    M = ((1, 0), (0, 1))
    a = a_first
    for x in runs:
        M = mat_mul(M, ((q, p * x), (0, q)) if a else ((q, 0), (p * x, q)))
        a = not a
    return M


def relation(runs, p, q):
    return len(runs) >= 2 and all(x > 0 for x in runs) and word(runs, p, q, True) == word(
        runs[::-1], p, q, False
    )


def factor_primes(n):
    ps, d = [], 2
    while d * d <= n:
        if n % d == 0:
            ps.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        ps.append(n)
    return ps


def phi(n):
    r = n
    for ell in factor_primes(n):
        r = r // ell * (ell - 1)
    return r


def main(folder: Path, ps: list[int], finite_path: Path | None = None, families: Path | None = None) -> int:
    finite_path = finite_path or folder / "finite.txt"
    families = families or folder / "families.jsonl.gz"
    errors = 0
    # F1
    finite = defaultdict(set)
    for line in opentext(finite_path).read().split("\n"):
        if not line.strip():
            continue
        p, q, *xs = map(int, line.split())
        if not relation(xs, p, q):
            print("F1 FAIL", p, q)
            errors += 1
        finite[p].add(q)
    for p in ps:
        need = {q for q in range(p + 1, LIMIT + 1) if gcd(p, q) == 1}
        miss = need - finite[p]
        print(
            f"F1 p={p}: {len(finite[p] & need)}/{len(need)} finite denominators verified; missing {sorted(miss)[:10]}"
        )
        errors += bool(miss)
    # families
    groups = defaultdict(list)
    n_fam = n_eval = 0
    with opentext(families) as fh:
        for line in fh:
            p, q0, M, *C = json.loads(line)
            if p not in ps:
                continue
            n_fam += 1
            P = p * p
            # P1
            if not all(
                isinstance(c, int) and c >= 0 for Ci in C for c in Ci
            ) or len(C) < 2 or not all(Ci and Ci[0] > 0 for Ci in C):
                print("P1 FAIL", p, q0, M)
                errors += 1
                continue
            # C1
            if (
                M % P
                or gcd(q0, M) != 1
                or not (LIMIT < q0 <= LIMIT + M)
                or max(factor_primes(M)) > LIMIT
            ):
                print("C1 FAIL", p, q0, M)
                errors += 1
            # P2
            D = sum(max(1, len(Ci) - 1) for Ci in C)
            for u in range(D + 1):
                q = q0 + M * u
                xs = [sum(c * comb(u, j) for j, c in enumerate(Ci)) for Ci in C]
                n_eval += 1
                if not relation(xs, p, q):
                    print("P2 FAIL", p, q0, M, "u =", u)
                    errors += 1
                    break
            groups[p, q0 % P].append((q0 % M, M))
    print(f"P1/P2: {n_fam} families, {n_eval} exact evaluations")
    # C2, C3
    for p in ps:
        P = p * p
        units = {r for r in range(1, P) if gcd(r, P) == 1}
        have = {r for (pp, r) in groups if pp == p}
        if have != units:
            print(f"C3 FAIL p={p}: residues missing {sorted(units - have)}")
            errors += 1
        for r in sorted(have):
            cls = groups[p, r]
            total = sum((Fraction(1, phi(M)) for _, M in cls), Fraction(0))
            if total != Fraction(1, phi(P)):
                print(f"C3 FAIL p={p} r={r}: density {total} != 1/{phi(P)}")
                errors += 1
            overlaps = 0
            for i in range(len(cls)):
                a, m = cls[i]
                for b, n in cls[i + 1 :]:
                    if (a - b) % gcd(m, n) == 0:
                        overlaps += 1
            if overlaps:
                print(f"C2 FAIL p={p} r={r}: {overlaps} overlapping pairs")
                errors += 1
        print(
            f"C2/C3 p={p}: {len(have)} unit residues mod {P}, classes disjoint and density exact"
            if not errors
            else f"p={p}: errors so far {errors}"
        )
    print("PASS" if errors == 0 else f"FAIL ({errors})")
    return 1 if errors else 0


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("folder", type=Path)
    ap.add_argument("ps", type=int, nargs="*")
    ap.add_argument("--finite", type=Path)
    ap.add_argument("--families", type=Path)
    a = ap.parse_args()
    sys.exit(main(a.folder, a.ps or [3, 4, 5, 6, 7, 8], a.finite, a.families))
