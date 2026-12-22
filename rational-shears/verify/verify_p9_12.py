"""Independent check (Claude, 2026-12-22) of Codex round-4 claim: every reduced p/q with 9 <= p <= 12 and
p < q <= 10^6 is a non-code (paper, Section 5). Written from the format description, not from data/p9-12/audit.py.

Route (different from Codex's partition check): verify every certificate, then cover the claim prime by prime.
  F   finite.txt lines are relations; every coprime p < q <= 225 has one.
  E   extra.txt.gz lines are relations.
  P   every family [p, q0, M, C1..Cm]: runs positive integers for all u >= 0, identity for all u (degree bound,
      evaluation at u = 0..D with math.comb), 225 < q0 <= 225 + M and gcd(q0, M) = 1.
  Q   every prime l with p < l <= N has a verified witness: finite (l <= 225), extra (p, l), or a verified family
      with l = q0 (mod M) and l >= q0.
  Composite q: a prime factor l > p gives a witness at p/l, scaled by q/l. If all prime factors are < p, the
  product d of factors first exceeding p satisfies p < d <= p^2 <= 144 and is in F.
Exits nonzero on any failure. Usage: python3 -I verify_p9_12.py data/p9-12 [N] [--finite F] [--extra F] [--families F] (plain or .gz).
Coverage is checked prime by prime up to N only; the partition and density of the classes beyond 10^6
(uncovered.txt) are checked by the certificate author's audit, not here
"""

import argparse
import gzip
import json
import sys
from collections import defaultdict
from math import comb, gcd
from pathlib import Path

PS = (9, 10, 11, 12)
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
    return (
        len(runs) >= 2
        and all(x > 0 for x in runs)
        and word(runs, p, q, True) == word(runs[::-1], p, q, False)
    )


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n**0.5) + 1):
        if s[i]:
            s[i * i :: i] = bytearray(len(s[i * i :: i]))
    return [i for i in range(n + 1) if s[i]]


def main(folder: Path, N: int, finite: Path | None = None, extra: Path | None = None, families: Path | None = None) -> int:
    finite = finite or folder / "finite.txt"
    extra = extra or folder / "extra.txt.gz"
    families = families or folder / "families.jsonl.gz"
    err = 0
    have = defaultdict(set)  # p -> denominators with a verified single witness
    for line in opentext(finite).read().split("\n"):
        if line.strip():
            p, q, *xs = map(int, line.split())
            if relation(xs, p, q):
                have[p].add(q)
            else:
                print("F FAIL", p, q)
                err += 1
    for p in PS:
        miss = [
            q for q in range(p + 1, LIMIT + 1) if gcd(p, q) == 1 and q not in have[p]
        ]
        if miss:
            print(f"F p={p}: missing {miss[:10]}")
            err += 1
    n_extra = 0
    with opentext(extra) as fh:
        for line in fh:
            if line.strip():
                p, q, *xs = map(int, line.split())
                n_extra += 1
                if relation(xs, p, q):
                    have[p].add(q)
                else:
                    print("E FAIL", p, q)
                    err += 1
    print(f"F/E: finite + {n_extra} extra rows checked")
    fam = defaultdict(lambda: defaultdict(dict))  # p -> M -> {q0 mod M: q0}
    n_fam = n_eval = 0
    with opentext(families) as fh:
        for line in fh:
            p, q0, M, *C = json.loads(line)
            if p not in PS:
                continue
            n_fam += 1
            ok = all(isinstance(c, int) and c >= 0 for Ci in C for c in Ci) and all(
                Ci and Ci[0] > 0 for Ci in C
            ) and len(C) >= 2
            ok = ok and M % (p * p) == 0 and gcd(q0, M) == 1 and LIMIT < q0 <= LIMIT + M
            if ok:
                D = sum(max(1, len(Ci) - 1) for Ci in C)
                for u in range(D + 1):
                    n_eval += 1
                    xs = [sum(c * comb(u, j) for j, c in enumerate(Ci)) for Ci in C]
                    if not relation(xs, p, q0 + M * u):
                        ok = False
                        break
            if ok:
                fam[p][M][q0 % M] = q0
            else:
                print("P FAIL", p, q0, M)
                err += 1
    print(f"P: {n_fam} families, {n_eval} exact evaluations")
    primes = primes_upto(N)
    for p in PS:
        mods = sorted(fam[p])
        uncovered = []
        for ell in primes:
            if ell <= p:
                continue
            if ell in have[p]:
                continue
            if any(
                (r := fam[p][M].get(ell % M)) is not None and ell >= r for M in mods
            ):
                continue
            uncovered.append(ell)
        print(
            f"Q p={p}: primes in ({p}, {N}] without a verified witness: {len(uncovered)} {uncovered[:10]}"
        )
        err += bool(uncovered)
    print("PASS" if not err else f"FAIL ({err})")
    return 1 if err else 0


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("folder", type=Path)
    ap.add_argument("N", type=int, nargs="?", default=10**6)
    ap.add_argument("--finite", type=Path)
    ap.add_argument("--extra", type=Path)
    ap.add_argument("--families", type=Path)
    a = ap.parse_args()
    sys.exit(main(a.folder, a.N, a.finite, a.extra, a.families))
