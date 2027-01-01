"""Independent numerical check of the round-6 localization (REPORT s. 'Localization theorem'), own code.

Lower bound (L), re-derived by hand: length >= sum_i [y_i - t + cos y_i / S - E_i + X_i (2 sin t - sin y_i - C cos y_i / S)]
  + W (S' - 2 sin t), using Y_i >= (1 - C X_i)/S (X_i > .10; weak form 1 - C X_i otherwise, coefficient of cos y_i
  then 1 and X_i (2 sin t - sin y_i - C cos y_i)), B_x = X_1 + X_2 - W, S' >= S, and E_i the deficit bound on a span
  2d = y_i - t: E = (m a^3 + (d - m a)^3)/3, m = floor(d/a) - 1 (for d >= a), or d^3/3 for d <= a... (report s. Error bound).
For each of the five tests and each a on a grid, search (t, y_1, y_2) for a positive margin
  min over the test's X-ranges of the bound  -  U,   U = 2(tan r + y - r + q) the upper comparison path.
Reports the smallest best margin over a. Numerical (mpmath 40 digits, grid search), not a certificate: Codex's
localize.py certifies with Arb; this confirms the tests from the text with my own choices.
"""

from __future__ import annotations

import sys

import mpmath as mp

mp.mp.dps = 40


def U_of(a):
    b = (mp.pi - a) / 2
    C, S = mp.cos(b), mp.sin(b)
    r = mp.mpf("0.290") + mp.mpf("0.305") * a
    X = 1 / (2 * mp.cos(r))
    q = (X - C) / S
    y = b - 2 * mp.atan(q)
    return 2 * (mp.tan(r) + y - r + q), b, C, S


def Ebound(a, span):
    d = span / 2
    if d <= a:
        return d**3 / 3
    m = int(mp.floor(d / a)) - 1
    return (m * a**3 + min(d - m * a, 2 * a) ** 3) / 3


def side(a, b, C, S, t, y, weak):
    """(constant, coefficient of X_i) for one side."""
    E = Ebound(a, y - t)
    if weak:
        return y - t + mp.cos(y) - E, 2 * mp.sin(t) - mp.sin(y) - C * mp.cos(y)
    return y - t + mp.cos(y) / S - E, 2 * mp.sin(t) - mp.sin(y) - C * mp.cos(y) / S


def best(a, test):
    U, b, C, S = U_of(a)
    ts = [mp.mpf(x) / 1000 for x in range(200, 420, 4)]
    ys = [mp.mpf(x) / 1000 for x in range(520, 820, 6)]
    top = -mp.inf
    for t in ts:
        if not S > 2 * mp.sin(t):
            continue
        sides = {}
        for y in ys:
            if y < b - 1e-9 and y - t >= 2 * a:
                sides[y] = (side(a, b, C, S, t, y, False), side(a, b, C, S, t, y, True))
        if not sides:
            continue
        for y1, (s1, w1) in sides.items():
            for y2, (s2, w2) in sides.items():
                (g1, u), (g2, v) = s1, s2
                if test == 1:  # X1 in [0, .10] (weak side), X2 in [0, 2.30]
                    g1, u = w1
                    val = (
                        g1
                        + g2
                        + min(0, u * mp.mpf("0.10"))
                        + min(0, v * mp.mpf("2.30"))
                    )
                elif (
                    test == 2
                ):  # B_x <= 1.027: common negative coefficient; W coefficient S - 2 sin t + u >= 0
                    if not (y1 == y2 and u < 0 and S - 2 * mp.sin(t) + u >= 0):
                        continue
                    val = g1 + g2 + u * mp.mpf("1.027")
                elif test == 3:  # X1 + X2 >= 1.074: common positive coefficient
                    if not (y1 == y2 and u > 0):
                        continue
                    val = g1 + g2 + u * mp.mpf("1.074")
                elif test == 4:  # X1 <= .479, X2 in [.548, .595], u < v
                    if not u < v:
                        continue
                    val = (
                        g1
                        + g2
                        + min(u * mp.mpf("0.479"), 0 * u + u * mp.mpf("0.479"))
                        + min(v * mp.mpf("0.548"), v * mp.mpf("0.595"))
                    )
                else:  # X1 >= .566, X2 in [.461, .508], u > v
                    if not u > v:
                        continue
                    val = (
                        g1
                        + g2
                        + u * mp.mpf("0.566")
                        + min(v * mp.mpf("0.461"), v * mp.mpf("0.508"))
                    )
                top = max(top, val - U)
    return top


def main() -> int:
    grid = [
        mp.mpf(x) for x in ("0.0005", "0.005", "0.02", "0.04", "0.06", "0.075", "0.085")
    ]
    bad = 0
    for test in range(1, 6):
        worst = min(best(a, test) for a in grid)
        bad += not worst > 0
        print(
            f"test {test}: smallest best margin over a = {mp.nstr(worst, 6)} {'OK' if worst > 0 else 'FAIL'}",
            flush=True,
        )
    print("ALL FIVE TESTS CONFIRMED" if not bad else f"{bad} TESTS NOT CONFIRMED")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
