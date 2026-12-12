"""Deterministic evaluator for the 3-D soft-covering bound (Claude, R40).
For Y ~ N(m e3, I_3), lambda(y) = a|y_perp|^2 + b y3^2 + c y3 + d (a > 0, b >= 0) and any 4 unit vectors u_i:
   W(m e3; U) <= Bnd := E lambda(Y) + 4 sup_theta Psi(theta),  Psi(theta) = E(<Y,u_theta> - lambda(Y))_+,
u_theta = (sin theta, 0, cos theta) (axial symmetry). Inner 2-D integral exact: sin(th) x1 - a|x|^2 = a s^2 - a|x - s e1|^2,
s = sin(th)/(2a), so the inner expectation is a E(T - |X - s e1|^2)_+ = 2a F(s^2/2, T/2), F(al, be) = E(N_be - M_al - 1)_+
(LEDGER C102), T = s^2 + (cos(th) y3 - b y3^2 - c y3 - d)/a. Outer: adaptive quadrature in y3 over {T > 0}."""
from __future__ import annotations
import math
import numpy as np
from scipy import integrate

def F(al: float, be: float) -> float:
    """E(N_be - M_al - 1)_+, M ~ Poi(al), N ~ Poi(be); truncated series, tail <= be * P(M > K)."""
    if be <= 0.0:
        return 0.0
    K = int(al + 10.0 * math.sqrt(al + 1.0) + 25)
    # h_k(be) = be - k + e^{-be} sum_{i<k} (k-i) be^i / i!
    tot = 0.0; pm = math.exp(-al); cum = 0.0; s0 = 0.0; s1 = 0.0; term = 1.0
    eb = math.exp(-be)
    for mm in range(K + 1):
        k = mm + 1
        # incremental: S_k = sum_{i<k}(k-i) be^i/i! = sum_{i<k} be^i/i! * (k - i); maintain A=sum be^i/i!, Bs=sum i be^i/i!
        s0 += term; s1 += (k - 1) * term; term *= be / k
        h = be - k + eb * (k * s0 - s1)
        tot += pm * max(h, 0.0)
        cum += pm; pm *= al / (k)
    return tot + be * max(0.0, 1.0 - cum)

def psi(th: float, m: float, a: float, b: float, c: float, d: float) -> float:
    s = math.sin(th) / (2 * a); ct = math.cos(th)
    def T(y): return s * s + (ct * y - b * y * y - c * y - d) / a
    def f(y): 
        t = T(y)
        return 0.0 if t <= 0 else 2 * a * F(s * s / 2, t / 2) * math.exp(-(y - m) ** 2 / 2) / math.sqrt(2 * math.pi)
    # T > 0 region: quadratic in y with leading coeff -b/a <= 0
    lo, hi = m - 12.0, m + 12.0
    if b > 1e-12:
        A_, B_, C_ = -b / a, (ct - c) / a, s * s - d / a
        disc = B_ * B_ - 4 * A_ * C_
        if disc <= 0: return 0.0
        r1 = (-B_ + math.sqrt(disc)) / (2 * A_); r2 = (-B_ - math.sqrt(disc)) / (2 * A_)
        lo, hi = max(lo, min(r1, r2)), min(hi, max(r1, r2))
    else:
        slope = (ct - c) / a; c0 = s * s - d / a
        if abs(slope) < 1e-14:
            if c0 <= 0: return 0.0
        else:
            root = -c0 / slope
            if slope > 0: lo = max(lo, root)
            else: hi = min(hi, root)
    if hi <= lo: return 0.0
    v, _ = integrate.quad(f, lo, hi, limit=200, epsabs=1e-12, epsrel=1e-10)
    return v

def Elam(m, a, b, c, d): return 2 * a + b * (1 + m * m) + c * m + d

def bound(x, m, ths=np.linspace(0, math.pi, 61)):
    a, b, c, d = x
    if a <= 0 or b < 0: return 1e9
    return Elam(m, a, b, c, d) + 4 * max(psi(t, m, a, b, c, d) for t in ths)

if __name__ == "__main__":
    import time
    for m, x in [(1, [0.151, 0.035, 0.592, 0.266]), (2, [0.13, 0.0, 0.864, 0.167]), (4.2, [0.067, 0.0, 0.964, 0.089])]:
        t0 = time.time(); bnd = bound(x, m)
        print(f"m={m}: sampled estimate over 61 angles (not a bound) {bnd:.5f} target {math.sqrt(m*m+1.412818):.5f} ({time.time()-t0:.2f}s)")
