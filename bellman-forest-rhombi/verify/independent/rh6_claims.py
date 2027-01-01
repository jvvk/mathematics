"""Direct numerical test of the round-6 elementary claims with the TRUE functions, own code.

Codex's constants.py/charges.py/pressure_check.py prove these claims from polynomial bounds at a = .085 plus
monotonicity in a. Here each claim is evaluated directly from the REPORT definitions (c, D_s, R, F, H_g) on fine
grids over a in (0, .085] and the other variables, in mpmath at 60 digits, and the smallest margin is reported.
This is an independent numerical confirmation of the claims (grid, not a certificate).
"""

from __future__ import annotations

import sys

import mpmath as mp

mp.mp.dps = 60
A_GRID = [
    mp.mpf(x)
    for x in (
        "1e-6",
        "1e-4",
        "0.001",
        "0.01",
        "0.02",
        "0.03",
        "0.04",
        "0.05",
        "0.06",
        "0.07",
        "0.08",
        "0.085",
    )
]


def c(x):
    return 2 * (x - mp.sin(x))


def Ds(s, d):
    return d - mp.sin(d) + s * (1 - mp.cos(d))


def Rexpr(u, v, g):
    return g - mp.tan(g / 2) * (mp.cos(u) + mp.cos(v)) - (u - mp.sin(u) + v - mp.sin(v))


def R(u, v, g):
    return mp.mpf(0) if g >= u + v else Rexpr(u, v, g)


def grid(lo, hi, n):
    lo, hi = mp.mpf(lo), mp.mpf(hi)
    return [lo + (hi - lo) * i / n for i in range(n + 1)]


results: list[tuple[str, mp.mpf]] = []


def claim(name, margin):
    results.append((name, margin))


def main() -> int:
    # C1  marginals at a cut d <= .396a are < .36 a^2; the opposite cut >= .604a has marginal > .364 a^2
    m = mp.inf
    m2 = mp.inf
    for a in A_GRID:
        for dl in grid(0, "0.396", 400):
            d = a * dl
            M1 = 1 - mp.cos(d) + mp.tan((a + d) / 2) * mp.sin(d)
            m = min(m, (mp.mpf("0.36") - max(M1, 2 * (1 - mp.cos(d))) / a**2))
        m2 = min(m2, 2 * (1 - mp.cos(mp.mpf("0.604") * a)) / a**2 - mp.mpf("0.364"))
    claim("C1 marginal at cut <= .396a below .36a^2", m)
    claim("C1 marginal at cut >= .604a above .364a^2", m2)

    # C2 slack lemma: d >= .32a impossible at an anchor (slope s >= 2.64a): s sin d beats the other marginal at u <= .68a
    def other(a, u):
        return max(2 * (1 - mp.cos(u)), 1 - mp.cos(u) + mp.tan((a + u) / 2) * mp.sin(u))

    claim(
        "C2 2.64a sin(.32a) > other marginal at .68a",
        min(
            (
                mp.mpf("2.64") * a * mp.sin(mp.mpf("0.32") * a)
                - other(a, mp.mpf("0.68") * a)
            )
            / a**2
            for a in A_GRID
        ),
    )
    claim(
        "C2 d > .25a forces s < 4.1a",
        min(
            (
                mp.mpf("4.1") * a * mp.sin(mp.mpf("0.25") * a)
                - other(a, mp.mpf("0.75") * a)
            )
            / a**2
            for a in A_GRID
        ),
    )

    # C3 anchor gain: min_d 12 (D_s(ad) + c(a(1-d)))/a^3 > 2.68 for s = 2.64a
    claim(
        "C3 anchored full gap >= 2.68 (a^3/12 units)",
        min(
            min(
                12 * (Ds(mp.mpf("2.64") * a, a * d) + c(a * (1 - d))) / a**3
                for d in grid(0, 1, 2000)
            )
            - mp.mpf("2.68")
            for a in A_GRID
        ),
    )
    claim(
        "C3' full internal gap >= .9999 (a^3/12 units)",
        min(
            min(12 * (c(a * d) + c(a * (1 - d))) / a**3 for d in grid(0, 1, 2000))
            - mp.mpf("0.9999")
            for a in A_GRID
        ),
    )

    # C4 R_* bound: 12 R(az, av, g)/a^3 <= 3.018 (z^2 + z^4/4) - 2 z^3 for z <= .5, v <= 1, g >= a
    m = mp.inf
    for a in A_GRID[
        2:
    ]:  # R/a^3 cancels catastrophically below 1e-3 even at 60 digits; leading term is a-free
        for z in grid(0, "0.5", 50)[1:]:  # z = 0: R = 0 = R_*(0) (g >= v), equality allowed (claim is <=)
            for v in grid(0, 1, 20):
                for gm in grid(1, 2, 60):
                    val = 12 * R(a * z, a * v, a * gm) / a**3
                    m = min(m, mp.mpf("3.018") * (z * z + z**4 / 4) - 2 * z**3 - val)
    claim("C4 R_* bound", m)

    # C5 pressure consequences (scaled k, j, T, H_g with a in units): .552 rule and p < .0965 thresholds
    def k(a, x):
        return (1 - mp.cos(a * x)) / a**2

    def jj(a, x):
        return mp.sin(a * x) / a

    def T(a, g):
        return mp.tan(a * g / 2) / a

    def Hg(a, g, u, v):
        return (k(a, g) - k(a, u) - k(a, v)) / (1 + mp.cos(a * g))

    claim(
        "C5 cut > .552 on free pure M forces H_g > .0965 (u,v <= .552 fails otherwise)",
        min(
            k(a, mp.mpf("0.552"))
            + T(a, 1) * jj(a, mp.mpf("0.552"))
            - max(
                2 * k(a, mp.mpf("0.448")),
                k(a, mp.mpf("0.448")) + T(a, mp.mpf("1.448")) * jj(a, mp.mpf("0.448")),
            )
            for a in A_GRID
        ),
    )
    claim(
        "C5' H_g at g>=1, cuts <= .552 is > .0965",
        min(
            Hg(a, 1, mp.mpf("0.552"), mp.mpf("0.552")) - mp.mpf("0.0965")
            for a in A_GRID
        ),
    )
    claim(
        "C6 n>=4, p < .0965 gives g < 1.33 (u <= 1, v <= .604)",
        min(
            Hg(a, mp.mpf("1.33"), 1, mp.mpf("0.604")) - mp.mpf("0.0965") for a in A_GRID
        ),
    )
    # C7 count theorem: total possible increase < .024 against extra midpoint charge >= .9999/12 (scaled a^3)
    claim(
        "C7 midpoint charge of a full gap (a^3 units) >= .9999/12",
        min((c(a / 2) * 2) / a**3 - mp.mpf("0.9999") / 12 for a in A_GRID),
    )

    bad = 0
    for name, mg in results:
        ok = mg > 0
        bad += not ok
        print(f"{'OK  ' if ok else 'FAIL'} {name}: min margin {mp.nstr(mg, 6)}")
    print("ALL CLAIMS HOLD ON THE GRID" if not bad else f"{bad} CLAIMS FAIL")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
