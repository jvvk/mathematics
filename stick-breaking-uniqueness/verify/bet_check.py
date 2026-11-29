"""Checks for "Breaking a stick evenly: the greedy assumption is not needed" (Claude).

Asserts every number quoted in the note and the structural facts about the BET sequence the proof relies on.
Standard library only; exits nonzero on failure; refuses to run under python3 -O.
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction as F

if not __debug__:
    sys.exit("run without -O: the checks are assert statements")

C = 1 / math.log(2)


def bet_points(n: int) -> list[float]:
    """The first n BET points b_j = log2(2j-1) mod 1."""
    return [math.log2(2 * j - 1) % 1.0 for j in range(1, n + 1)]


def sticks(points: list[float]) -> list[float]:
    """Stick lengths on the circle of circumference one cut at the given points."""
    p = sorted(points)
    return [(p[(i + 1) % len(p)] - p[i]) % 1.0 or 1.0 for i in range(len(p))]


def main() -> None:
    # Section 2: the constants and the four-point example
    assert abs(C - 1.4427) < 5e-5 and abs(C / 2 - 0.7213) < 5e-5
    L4 = [math.log2(5 / 4), math.log2(6 / 5), math.log2(7 / 6), math.log2(8 / 7)]
    for x, q in zip(L4, (0.3219, 0.2630, 0.2224, 0.1926)):
        assert abs(x - q) < 5e-5, (x, q)
    assert abs(sum(L4) - 1) < 1e-12
    assert abs(4 * max(L4) - 1.2877) < 5e-5 and 4 * max(L4) < C
    assert abs(4 * min(L4) - 0.7706) < 5e-5 and 4 * min(L4) > C / 2
    assert abs(max(L4) / min(L4) - 1.67) < 5e-3
    # BET: after n points the sticks are log2((i+1)/i), n <= i < 2n, and the three bounds hold strictly
    for n in range(1, 4001):
        got = sorted(sticks(bet_points(n)), reverse=True)
        want = [math.log2((i + 1) / i) for i in range(n, 2 * n)]
        assert len(got) == len(want) == n, n
        assert max(abs(a - b) for a, b in zip(got, want)) < 1e-9, n
        M, m = got[0], got[-1]
        assert n * M < C and n * m > C / 2 and M / m < 2, n
    # Section 4: I_8 cannot exist after four points
    assert abs(C / 8 - 0.1803) < 5e-5
    # Lemma 2 consequence on BET: c/(n+1) < l_n < c/n with l_n = log2((n+1)/n)
    for n in range(1, 100001):
        ln = math.log2((n + 1) / n)
        assert C / (n + 1) < ln < C / n, n
    # Proof, part 4: the two bounding sums differ by exactly c/(2^k n (n+1)) (checked without the factor c)
    for n in range(1, 30):
        for k in range(0, 9):
            q = 2 ** k
            upper = sum(F(1, q * n + j) for j in range(q))
            lower = sum(F(1, q * n + j) for j in range(1, q + 1))
            assert upper - lower == F(1, q * n * (n + 1)), (n, k)
    # Section 6: the non-greedy start in units of 1/96
    st2, st3 = [F(35, 96), F(61, 96)], [F(24, 96), F(35, 96), F(37, 96)]
    for st in (st2, st3):
        k = len(st)
        assert k * max(st) < C and k * min(st) > C / 2 and max(st) / min(st) < 2
    assert abs(float(3 * max(st3)) - 1.16) < 5e-3 and 3 * min(st3) == F(3, 4)
    assert abs(float(max(st3) / min(st3)) - 1.54) < 5e-3
    assert F(37, 96) > F(35, 96)  # the new piece is longer than an old one: not greedy
    assert 4 * F(35, 96) == F(35, 24) and float(F(35, 24)) > C and abs(float(F(35, 24)) - 1.458) < 5e-4
    # Section 6: the ratio bound follows from the two size bounds: (c/n) / (c/(2n)) = 2
    assert F(1, 1) / F(1, 2) == 2
    print("bet_check: all checks passed")


if __name__ == "__main__":
    main()
