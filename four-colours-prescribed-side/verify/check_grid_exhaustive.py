"""Exhaustive check of Proposition 2 on a finite rational grid, sharing no code with check_random_exact.py.

Grid: all points a/L, b/L with |a|, |b| <= N*L, where L = lcm(1..Q). In integer coordinates (a, b) the colour of
(a/L, b/L) is floor(2ab / L^2) mod 4, computed with integer floor division. An area-1 parallelogram with a horizontal
side is two horizontal pairs with the same signed length s (in grid units) on rows b and b + t with |s*t| = L^2
(area s*t/L^2). Every such configuration inside the grid is enumerated; vertical sides by symmetry of the colouring
in (a, b). Exits nonzero if any is monochromatic.
"""
import sys
from math import lcm

if not __debug__:
    sys.exit("refusing to run under python -O")

N, Q = 2, 6
COLOURS = 4
AREA_NUM = 1          # area of the tested parallelograms is AREA_NUM


def main() -> int:
    L = lcm(*range(1, Q + 1))
    R = N * L
    target = AREA_NUM * L * L

    def col(a: int, b: int) -> int:
        return ((2 * a * b) // (L * L)) % COLOURS

    # pairs[(row b, length s)] = set of colours k having a colour-k pair of that length on that row
    rows = range(-R, R + 1)
    pairs: dict[tuple[int, int], set[int]] = {}
    for b in rows:
        cols = [col(a, b) for a in rows]
        for s in range(1, 2 * R + 1):
            ks = {cols[i] for i in range(len(cols) - s) if cols[i] == cols[i + s]}
            if ks:
                pairs[(b, s)] = ks
    checked = bad = 0
    for (b, s), ks in pairs.items():
        if target % s:
            continue
        t = target // s
        for b2 in (b + t, b - t):
            other = pairs.get((b2, s))
            checked += 1
            if other and ks & other:
                bad += 1
    print(f"grid {2 * R + 1}^2 (N={N}, Q={Q}), colours {COLOURS}, area {AREA_NUM}: row-pair checks {checked}, "
          f"monochromatic {bad}")
    if not (bad == 0 and checked > 0):
        print("FAIL: claim violated")
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
