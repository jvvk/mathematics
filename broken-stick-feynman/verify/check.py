"""The programs compared with the numbers stated in the note, at fast settings (about two minutes on one core).
Monte Carlo checks use smaller samples than the paper; series.py pslq runs the integer-relation search.

  triangle   : the hinge coordinates give the triangle probability 1/4                 (marked.py control)
  hinge      : p_3 by the hinge quadrature, inner 24 / outer 16, = 0.0125749944167 within 1e-12
  sectors    : p_3 by sector decomposition of the simplex form, order 32, within 2e-12
  identity   : Theorem 1 by Monte Carlo on both sides for n = 2, 3, 4                  (general_n.py)
  qmc        : the C program: marked mode = p_3, unordered = 0.0652817, no-merge mutant = 30 p_3
  exact      : Theorem 2 against the hinge quadrature, the partial sums and error bounds of Table 2, the printed digits
  converge   : (only when named, about five minutes) both quadrature sequences of Section 6 at the orders quoted
  montecarlo : plain Monte Carlo of the Cayley-Menger condition agrees with p_3 and excludes 1/79

Usage: python3 check.py [name ...]
"""
from __future__ import annotations

import math
import pathlib
import re
import subprocess
import sys

import numpy as np

import feynman_hp
import general_n
import marked
import series

HERE = pathlib.Path(__file__).resolve().parent
P3 = 0.0125749944167
PU = 0.0652817


def triangle() -> None:
    v = marked.triangle_control(16)
    assert abs(v - 0.25) < 1e-10, v
    print(f"triangle: {v:.14f}")


def hinge() -> None:
    v = marked.p_marked_cyl(24, 16)
    assert abs(v - P3) < 1e-12, v
    print(f"hinge: p_3 = {v:.15f}")


def sectors() -> None:
    v = 8 * 6 * feynman_hp.sector(0, 32) / math.pi
    assert abs(v - P3) < 2e-12, v
    print(f"sectors: p_3 = {v:.15f}")


def converge() -> None:
    a, b = marked.p_marked_cyl(24, 16), marked.p_marked_cyl(40, 24)
    assert abs(a - b) < 4e-13 and abs(b - P3) < 5e-14, (a, b)
    print(f"converge: hinge {a:.16f}, {b:.16f}")
    for order, stated in ((24, 383), (28, 216), (32, 180), (36, 171), (40, 168), (44, 168)):
        v = 8 * 6 * feynman_hp.sector(0, order) / math.pi
        want = 0.0125749944 + stated / 10**13
        assert abs(v - want) <= 5.1e-14, (order, v, want)
        print(f"converge: order {order}: {v:.14f}", flush=True)


def identity() -> None:
    rng = np.random.default_rng(142983)
    assert abs(general_n.C(2) - 1 / math.sqrt(math.pi)) < 1e-15 and abs(general_n.C(3) - 4 / math.pi) < 1e-15
    for n in (2, 3, 4):
        a, sa = general_n.direct(n, 2 * 10**6, rng)
        b, sb = general_n.parametric(n, 2 * 10**6, rng)
        z = abs(a - b) / math.hypot(sa, sb)
        assert z < 4, (n, a, b, z)
        print(f"identity: n={n}: direct {a:.6g} parametric {b:.6g} ({z:.1f} se)")
    b3, s3 = general_n.parametric(3, 2 * 10**6, rng)
    assert abs(b3 - P3) < 4 * s3, (b3, s3)


def _run(binary: pathlib.Path, *args: str) -> tuple[float, float]:
    out = subprocess.run([str(binary), *args], capture_output=True, text=True, timeout=600, check=True).stdout
    m = re.search(r"^\S+ map=\d+ N=\S+ reps=\d+ mean=([\d.]+) se=([\d.e+-]+)", out, re.M)
    return float(m.group(1)), float(m.group(2))


def qmc(binary: pathlib.Path | None = None) -> None:
    if binary is None:
        binary = HERE / "unmarked"
        subprocess.run(["cc", "-O2", "-o", str(binary), str(HERE / "unmarked.c"), "-lm"], check=True)
    m, sm = _run(binary, "marked", "20", "16", "7")
    assert abs(m - P3) < 4 * sm, (m, sm)
    u, su = _run(binary, "unmarked", "22", "16", "7")
    assert abs(u - PU) < 4 * math.hypot(su, 3e-7), (u, su)
    x, sx = _run(binary, "nomerge", "18", "8", "7")
    assert abs(x - 30 * P3) < 4 * sx, (x, sx)
    print(f"qmc: marked {m:.9f}, unordered {u:.7f} +- {su:.1e}, no merging {x:.5f} = 30 p_3")


def exact() -> None:
    from mpmath import mp, mpf
    mp.dps = 260
    r = series.moments(230)
    top = series.partial(r, 230)
    digits = "0.01257499441669883314740796860330301590400848644815266787885285163492071491483148535865750813675903780"
    assert series.tail(230) < mpf(10) ** -101 and mp.nstr(top, 105, strip_zeros=False).startswith(digits), top
    assert abs(float(top) - marked.p_marked_cyl(24, 16)) < 1e-12
    for n, shown, bound in ((10, "0.0125748943290055512739", 4.3e-2), (20, "0.0125749944157384859888", 6.7e-6),
                            (40, "0.0125749944166988331472", 2.3e-14), (80, "0.0125749944166988331474", 2.6e-32)):
        v, t = series.partial(r, n), series.tail(n)
        assert mp.nstr(v, 30).startswith(shown) and abs(v - top) <= t <= bound < 1.03 * t, (n, v, t)
    assert mp.nstr(2880 / top, 20).startswith("229025.946617959")
    # m^5 / t_m from the tables of East, Hendriksen and Park (arXiv 2112.00899), m = 3000, 10000, 20000
    for ratio, excess in ((229088.0784, 62.1), (229036.6862, 10.7), (229029.8097, 3.9)):
        assert abs(ratio - float(2880 / top) - excess) < 0.05
    with mp.workdps(15):  # p3 must keep its digits when called at low precision
        v60 = series.p3(60)
    assert abs(v60 - top) < mpf(10) ** -60
    print(f"exact: p_3 = {mp.nstr(top, 30)}")


def montecarlo() -> None:
    p, se = marked.monte_carlo(2 * 10**8, seed=3)  # se about 7.9e-6; 1/79 - p_3 = 8.3e-5
    assert abs(p - P3) < 4 * se and abs(p - 1 / 79) > 4 * se, (p, se)
    print(f"montecarlo: {p:.6f} +- {se:.6f} (1/79 = {1/79:.6f})")


CHECKS = dict(triangle=triangle, hinge=hinge, sectors=sectors, identity=identity, qmc=qmc, exact=exact, montecarlo=montecarlo, converge=converge)

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O: the checks are assertions")
    names = sys.argv[1:] or [n for n in CHECKS if n != "converge"]
    if set(names) - set(CHECKS):
        raise SystemExit(f"unknown check; choose from {', '.join(CHECKS)}")
    for name in names:
        CHECKS[name]()
    print("ALL CHECKS PASS" if not sys.argv[1:] else f"PASS: {', '.join(names)}")
