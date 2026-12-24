"""Independent recheck (Python standard library, no PARI, no code shared with the PARI programs).

Direct search: for 1 <= t <= T and |x| <= X, list every y = x^2 + t(x+1)^2 > 1 whose square is
z^2 + t(z+1)^2 for an integer z (z = (-t +- s)/(t+1) with s^2 = (t+1)y^2 - t).
Asserts that the solutions found with t <= 150 are exactly the rows of the paper's Table 1 that fall
in the window, and that every row of Table 1 is found; then reports the t <= T_wide window.
Usage: python3 -I recheck.py [X] [T_wide] [X_wide]   (defaults 20000 3000 3000)
"""
import math
import sys

TABLE = {  # t: set of (y, x, z), Table 1 of the paper (1 <= t <= 150)
    1: {(5, -2, -4), (5, -2, 3), (5, 1, -4), (5, 1, 3)},
    2: {(41, 3, 23)},
    4: {(89, -5, 39)},
    5: {(29, -3, 11)},
    7: {(11, -2, 3), (781, 9, -277)},
    9: {(13, -2, -5)},
    17: {(21, -2, 4), (441, 4, 103)},
    77: {(309, 1, 34)},
}


def solutions(t: int, xmax: int) -> set[tuple[int, int, int]]:
    out: set[tuple[int, int, int]] = set()
    for x in range(-xmax, xmax + 1):
        y = x * x + t * (x + 1) ** 2
        if y <= 1:
            continue
        D = (t + 1) * y * y - t
        s = math.isqrt(D)
        if s * s != D:
            continue
        for sg in (s, -s):
            if (sg - t) % (t + 1) == 0:
                z = (sg - t) // (t + 1)
                assert z * z + t * (z + 1) ** 2 == y * y
                out.add((y, x, z))
    return out


def main() -> None:
    X = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    TW = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    XW = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
    assert X >= 277, "window must contain every Table 1 row"
    for t in range(1, 151):
        got = solutions(t, X)
        want = TABLE.get(t, set())
        if got != want:
            print(f"FAIL t={t}: found {sorted(got)}, Table 1 has {sorted(want)}")
            sys.exit(1)
    print(f"t <= 150, |x| <= {X}: exactly the rows of Table 1")
    wide = sorted(t for t in range(1, TW + 1) if solutions(t, XW))
    print(f"t <= {TW}, |x| <= {XW}: solutions with y > 1 only for t in {wide}")
    if wide != [1, 2, 4, 5, 7, 9, 17, 77]:
        print("FAIL wide window")
        sys.exit(1)
    print("RECHECK PASS")


if __name__ == "__main__":
    main()
