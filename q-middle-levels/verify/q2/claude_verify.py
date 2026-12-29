"""Independent check of a claimed Hamilton cycle in the middle levels of the subspace lattice of F_2^7.

Input: one subspace per line, listed as its nonzero vectors (integers 1..127, bit i = coordinate i).
Checks: each line is a subspace of dimension 3 or 4 (closed under XOR, size 7 or 15); all lines distinct; every
3- and 4-dimensional subspace of F_2^7 occurs (counts equal the Gaussian binomials, computed here independently by
brute force); dimensions alternate; each consecutive pair, including last-first, is a strict containment.
"""

import sys
from itertools import combinations
if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")


def is_subspace(s: frozenset[int]) -> bool:
    return all((a ^ b) in s for a in s for b in s if a != b)


def span(gens: tuple[int, ...]) -> frozenset[int]:
    out = {0}
    for g in gens:
        out |= {x ^ g for x in out}
    return frozenset(out - {0})


def all_subspaces(dim: int) -> set[frozenset[int]]:
    found: set[frozenset[int]] = set()
    for gens in combinations(range(1, 128), dim):
        s = span(gens)
        if len(s) == 2**dim - 1:
            found.add(s)
    return found


def main(path: str) -> None:
    rows = [frozenset(map(int, line.split())) for line in open(path) if line.strip()]
    n = len(rows)
    assert all(0 < x < 128 for r in rows for x in r), "vector out of range"
    assert all(len(r) in (7, 15) for r in rows), "a line is not of size 7 or 15"
    assert all(is_subspace(r) for r in rows), "a line is not closed under XOR"
    assert len(set(rows)) == n, "repeated vertex"
    sizes = [len(r) for r in rows]
    assert all(sizes[i] != sizes[(i + 1) % n] for i in range(n)), (
        "dimensions do not alternate"
    )
    for i in range(n):
        a, b = rows[i], rows[(i + 1) % n]
        assert (a < b) or (b < a), (
            f"positions {i},{(i + 1) % n} not a strict containment"
        )
    three = all_subspaces(3)
    four = (
        {
            frozenset(x)
            for x in (span(g) for g in combinations(range(1, 128), 4))
            if len(x) == 15
        }
        if False
        else None
    )
    got3 = {r for r in rows if len(r) == 7}
    got4 = {r for r in rows if len(r) == 15}
    assert got3 == three, f"3-spaces: cycle has {len(got3)}, F_2^7 has {len(three)}"
    # 4-spaces counted by duality-free brute force: every 4-space is the span of a 3-space and one more vector
    four = {
        span(tuple(sorted(t)) + (v,))
        for t in three
        for v in range(1, 128)
        if v not in t
    }
    assert got4 == four, f"4-spaces: cycle has {len(got4)}, F_2^7 has {len(four)}"
    print(
        f"OK: Hamilton cycle on {n} vertices ({len(three)} three-spaces, {len(four)} four-spaces), closed, all edges strict containments"
    )


if __name__ == "__main__":
    main(sys.argv[1])
