"""q/354383: rigorous enclosure of the optimal constant c* = sup_n (lambda_n - n/4).

Upper bound (valid for every n <= N0, and for all n under the odd-denominator hypothesis):
  phi = f - 1/4 = phi_M + psi_M (Fourier truncation at |m| <= M).  With g_M(x) = -sum_{0<m<=M} fhat(m) sin(m(x-1/2))/sin(m/2)
  (so g_M(x) - g_M(x+1) = phi_M(x)), sum_{k<=n} phi_M(theta+k) = g_M(theta+1) - g_M(theta+n+1) <= osc(g_M), and
  |sum_{k<=n} psi_M(theta+k)| <= (B_J - B_M) + n T_J.  osc(g_M) is enclosed on a grid with a second-derivative bound.
Lower bound: E_n(theta) evaluated in interval arithmetic at an explicit (n, theta).
Run: sage -python constant.py   (SageMath 10; about 25 seconds)
"""

import numpy as np
from math import ceil, floor
from sage.all import RealIntervalField

RI = RealIntervalField(64)
M, NGRID = 601, 8192
pi = RI.pi()


def fhat(m: int):
    if m == 2:
        return RI(1) / 8
    if m % 2 == 0:
        return RI(0)
    return -2 * (m * pi / 2).sin() / (pi * m * (m * m - 4))


ms = [2] + list(range(1, M + 1, 2))
coef = [
    (m, fhat(m) / (RI(m) / 2).sin()) for m in ms
]  # g_M(x) = -sum c_m sin(m(x - 1/2))
L2 = sum(RI(m) ** 2 * abs(c) for m, c in coef)  # |g_M''| <= L2


def g_and_dg(x):
    y = x - RI(1) / 2
    g, dg = RI(0), RI(0)
    for m, c in coef:
        g -= c * (m * y).sin()
        dg -= c * m * (m * y).cos()
    return g, dg


def upper_osc():
    h = 2 * pi / NGRID
    gmax, gmin = None, None
    for i in range(NGRID):
        x = RI(i) * h
        g, dg = g_and_dg(x)
        slack = abs(dg) * h / 2 + L2 * h**2 / 8
        hi, lo = (g + slack).upper(), (g - slack).lower()
        gmax = hi if gmax is None else max(gmax, hi)
        gmin = lo if gmin is None else min(gmin, lo)
    return RI(gmax) - RI(gmin), L2


def B_partial(J: int):
    s = 1 / (4 * RI(1).sin())
    for j in range(1, J + 1, 2):
        s += 4 / (pi * j * abs(RI(j * j - 4)) * abs((RI(j) / 2).sin()))
    return s


def lower_bound():
    # locate a near-maximal (n, theta) in floats, then evaluate rigorously
    th = np.linspace(0, 2 * np.pi, 200000, endpoint=False)
    best = (-1.0, 0, 0.0)
    for n in (27, 316, 360, 649, 693, 737, 1026, 1070):
        k = np.arange(1, n + 1)[:, None]
        v = (np.maximum(np.cos(k + th[None, :]), 0) ** 2).sum(0) - n / 4
        i = int(v.argmax())
        if v[i] > best[0]:
            best = (float(v[i]), n, float(th[i]))
    _, n, t = best
    T = RI(t)
    tot = RI(0)
    for k in range(1, n + 1):
        c = (T + k).cos()
        if c.lower() > 0:
            tot += c**2
        elif c.upper() < 0:
            pass
        else:
            raise RuntimeError("cos straddles 0; move theta")
    return tot - RI(n) / 4, n, t


if __name__ == "__main__":
    osc, L2v = upper_osc()
    BJ0, BM = B_partial(200_001), B_partial(M)
    tail = (
        BJ0 - BM + RI("4.9e-9")
    )  # j in (M, J0] exactly; beyond J0 by the dyadic lemma (<= 4.816e-9)
    cplus = osc + tail
    low, n, t = lower_bound()
    # Advertised bounds, enforced (the run fails if any is not certified).
    assert osc < RI("1.046634831"), osc
    assert cplus + RI("1e-9") < RI("1.0466384"), cplus
    assert low > RI("1.0466327"), low
    assert (n, f"{t:.6f}") == (693, "4.858379"), (n, t)
    print(f"M = {M}, grid {NGRID}, L2 = {float(L2v.upper()):.3f}")
    print(
        f"osc(g_M) <= {float(ceil(osc.upper() * 10**9)) / 10**9:.9f};  tail (B_J - B_M) <= {float(tail.upper()):.3e}"
    )
    print(
        f"UPPER: E_n <= {float(cplus.upper()):.9f} + n*T_J  (so for all n <= 10^3050, E_n <= {float(cplus.upper()) + 1e-9:.8f})"
    )
    print(f"LOWER: E_{n}(theta = {t:.6f}) >= {float(floor(low.lower() * 10**9)) / 10**9:.9f}")
    print(f"=> c* >= {float(floor(low.lower() * 10**7)) / 10**7:.7f} (all n);  max_(n <= 10^3050) E_n in [{float(floor(low.lower() * 10**7)) / 10**7:.7f}, {float(ceil((cplus.upper() + RI('1e-9').upper()) * 10**7)) / 10**7:.7f}]. "
          f"The all-n upper bound needs the odd-denominator hypothesis (Theorem D).")
