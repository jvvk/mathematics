"""Independent check of the tilings printed by "tile_dump N N maxk 0" (MO 380490).

Usage: ./tile_dump N N 40 0 | python3 -I check_dump.py N

Reads lines "T <animal 10 ints> | p q s | <placed cells>" from stdin. For each tiling:
  1. the animal has five distinct cells and fits in the N x N box;
  2. every placed copy (5 consecutive cells) is a translate of a ROTATION of the animal (no reflections);
  3. p, q > 0 and the placed cells meet every class of Z^2 / L exactly once, L = <(p,0), (s,q)>, using its own
     reduction (d in L iff q | dy and p | dx - (dy/q) s).
A torus tiling lifts to a periodic tiling of the plane.

Completeness does not use the totals printed by tile_dump. No two animals may agree up to translation, rotation and
reflection, and the sizes of their orbits must add up to the number of all 5-cell sets, up to translation, that fit in the
box. That number is computed here by inclusion and exclusion over bounding boxes.
"""

import sys
from math import comb

ROT = [
    lambda x, y: (x, y),
    lambda x, y: (-y, x),
    lambda x, y: (-x, -y),
    lambda x, y: (y, -x),
]


def shape(cells: list[tuple[int, int]]) -> tuple:
    mx = min(c[0] for c in cells)
    my = min(c[1] for c in cells)
    return tuple(sorted((x - mx, y - my) for x, y in cells))


def boxed_sets(n: int) -> int:
    """5-cell sets up to translation with bounding box at most n x n."""

    def subsets(w: int, h: int) -> int:
        return comb(w * h, 5) if w > 0 and h > 0 else 0

    second = ((0, 1), (1, -2), (2, 1))  # sets touching both sides: f(w) - 2 f(w-1) + f(w-2)
    return sum(
        c * d * subsets(w - i, h - j)
        for w in range(1, n + 1)
        for h in range(1, n + 1)
        for i, c in second
        for j, d in second
    )


def main() -> None:
    n = int(sys.argv[1])
    seen_animals: set[bytes] = set()
    covered = tilings = largest = 0
    for line in sys.stdin:
        if line.startswith("BOX"):
            continue
        assert line.startswith("T "), ("no tiling", line)
        head, lat, body = line[1:].split("|")
        a = list(map(int, head.split()))
        animal = [(a[i], a[i + 1]) for i in range(0, 10, 2)]
        assert len(a) == 10 and len(set(animal)) == 5, line
        base = shape(animal)
        assert max(max(c) for c in base) < n, ("outside the box", line)
        p, q, s = map(int, lat.split())
        assert p > 0 and q > 0, line
        b = list(map(int, body.split()))
        placed = [(b[i], b[i + 1]) for i in range(0, len(b), 2)]
        rots = {shape([f(x, y) for x, y in animal]) for f in ROT}
        assert len(placed) % 5 == 0 and len(placed) == p * q, line
        for t in range(0, len(placed), 5):
            assert shape(placed[t : t + 5]) in rots, ("not a rotation", line)
        seen = set()
        for x, y in placed:
            yr = y % q
            k = (y - yr) // q
            xr = (x - k * s) % p
            assert (xr, yr) not in seen, ("overlap", line)
            seen.add((xr, yr))
        assert len(seen) == p * q
        orbit = rots | {shape([(-x, y) for x, y in r]) for r in rots}
        key = bytes(v for c in min(orbit) for v in c)
        assert key not in seen_animals, ("repeated animal", line)
        seen_animals.add(key)
        covered += len(orbit)
        tilings += 1
        largest = max(largest, p * q)
    assert covered == boxed_sets(n), ("missing animals", covered, boxed_sets(n))
    print(
        f"OK: {tilings} animals, all that fit in the {n} x {n} box, each with a verified rotation-only periodic tiling; "
        f"largest period area {largest}"
    )


if __name__ == "__main__":
    main()
