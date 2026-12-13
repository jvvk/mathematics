#!/usr/bin/env python3
"""Assert the numbers quoted in Section 7 from the recorded drift outputs. Exits nonzero on failure.

rates.txt (from rates.cpp): columns h, n, meanDiff(n/4), meanDiff(n/2), meanDiff(n), slope g, g/h, g/h^1.5,
g/h^2, first sampled inversion. decompose.txt (from decompose.cpp): h, n, G/h^2, (G+E)/h^2, E/h^2, (G+E)/G.
These are binary64 measurements, not proofs; the script checks that the paper reports them correctly.
"""

import math
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent


def table(name: str) -> list[list[float]]:
    rows = []
    for line in (HERE / name).read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            rows.append([float(x) for x in line.split()])
    return rows


def lsq_slope(xs: list[float], ys: list[float]) -> float:
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum(
        (x - mx) ** 2 for x in xs
    )


def main() -> None:
    rates = table("rates.txt")
    assert len(rates) == 25, f"{len(rates)} rates, paper says 25"
    hs = [r[0] for r in rates]
    assert math.isclose(min(hs), 0.002) and math.isclose(max(hs), 0.08)
    for cap, count, expo in ((0.08, 25, 1.67), (0.02, 15, 1.76), (0.01, 9, 1.85)):
        sub = [r for r in rates if r[0] <= cap + 1e-12]
        assert len(sub) == count, (cap, len(sub))
        p = lsq_slope([math.log(r[0]) for r in sub], [math.log(r[5]) for r in sub])
        assert round(p, 2) == expo, (
            f"exponent {p:.4f} for h <= {cap}, paper says {expo}"
        )
    med = median(r[8] for r in rates if r[0] <= 0.01 + 1e-12)
    assert round(med, 2) == 1.17, f"median g/h^2 {med}"
    logphi = math.log((1 + math.sqrt(5)) / 2)
    for h, stages, bound in ((0.08, 147, 230), (0.05, 580, 700), (0.02, 1250, 1430)):
        g = next(r[5] for r in rates if math.isclose(r[0], h))
        assert round(logphi / g) == stages and stages < bound, (h, logphi / g)

    dec = {r[0]: r for r in table("decompose.txt")}
    assert len(dec) == 12, f"{len(dec)} rates in decompose.txt, paper says 12"
    rows = {
        0.08: (4.01, -3.49, 0.129),
        0.05: (2.50, -2.18, 0.132),
        0.02: (6.07, -5.13, 0.156),
        0.01: (4.44, -3.74, 0.159),
        0.004: (11.18, -9.38, 0.161),
        0.002: (15.00, -13.88, 0.075),
    }
    for h, (g, e, frac) in rows.items():
        r = dec[h]
        assert (round(r[2], 2), round(r[4], 2), round(r[5], 3)) == (g, e, frac), (h, r)
        assert math.isclose(r[2] + r[4], r[3], abs_tol=1e-5), f"G + E != drift at {h}"
    fracs = [r[5] for r in dec.values()]
    assert all(f > 0 for f in fracs)
    assert (round(100 * min(fracs), 1), round(100 * max(fracs), 1)) == (7.5, 21.7), (
        min(fracs),
        max(fracs),
    )
    assert min(fracs) == dec[0.002][5], (
        "the smallest rate should have the smallest retained fraction"
    )
    print("OK: Section 7 numbers match rates.txt and decompose.txt")


if __name__ == "__main__":
    main()
