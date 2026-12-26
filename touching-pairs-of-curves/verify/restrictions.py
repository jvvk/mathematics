"""Restrict the full diagram D_d (d <= 6) to every four-element label set; compare with the closure's diagrams.

Usage: python3 restrictions.py [dmax]   (runs closure.py first, in memory)
Each restriction is put in the closure's canonical form (labels renamed 0<1<2<3): the six pair types in the
order 01,02,03,12,13,23, and for each label its meeting order. Checks that every restriction is one of the
closure's diagrams and that for d = 6 all 246 occur.
"""
from __future__ import annotations

import sys
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import closure as C  # noqa: E402
import full_diagrams as F  # noqa: E402


def full(d: int):
    n = 1 << d
    S = [F.bits(x, d) for x in range(n)]
    T = {(i, j): F.ptype(S[i], S[j]) for i, j in combinations(range(n), 2)}
    t = lambda a, b: T[int(a, 2), int(b, 2)]
    rank = [[0] * n for _ in range(n)]
    for i, j, k in combinations(range(n), 3):
        a, b, c = F.triple_out(S[i], S[j], S[k], t)
        rank[i][k if a == "1" else j] += 1
        rank[j][k if b == "1" else i] += 1
        rank[k][j if c == "1" else i] += 1
    return T, rank


def main() -> None:
    closure = C.main()
    dmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    for d in range(2, dmax + 1):
        T, rank = full(d)
        seen = set()
        count = 0
        for Q in combinations(range(1 << d), 4):
            types = "".join(T[Q[a], Q[b]] for a, b in combinations(range(4), 2))
            orders = tuple(
                tuple(sorted((y for y in range(4) if y != x), key=lambda y: rank[Q[x]][Q[y]])) for x in range(4)
            )
            seen.add((types, orders))
            count += 1
        assert seen <= closure, f"d={d}: restriction not produced by the closure"
        print(f"d={d}: {count} four-label restrictions, {len(seen)} distinct diagrams, all in the closure")
        if d == 6:
            assert count == 635376 and len(seen) == len(closure) == 246


if __name__ == "__main__":
    main()
