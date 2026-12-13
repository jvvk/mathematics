"""Series engine for PROOF8, r = 9 (Claude, 2026-12-12). Series in S with q = y_8 = S^2 (exact), y_k = 1 on J,
y_k = q Z_k off J. G(Z) = root equation g(qZ)/(19 q) with q^10/19 eliminated via the root Z = 1."""
from math import comb
from _ser_src import Ser   # truncated power series class (my PROOF9 engine)
from p8engine import A
def mk(Fd, m, c): return Ser(Fd, m, c)
def coeffs(Fd, m, J, Z):
    """returns b (dict) and b8q = b_8/q; Z: dict k -> Ser for k off J (k >= 9), missing = exact 0."""
    one = Ser.const(Fd, m, 1); zero = Ser(Fd, m)
    b = {20: one, 19: -one}
    for k in range(18, 8, -1):
        y = one if k in J else (Z[k].shift(2) if k in Z else zero)
        b[k] = -sum((comb(20 - k, i - k) * b[i] * y ** (i - k) for i in range(k + 1, 21)), zero)
    q = one.shift(2)
    b8q = -sum((comb(12, i - 8) * b[i] * q ** (i - 9) for i in range(9, 21)), zero)
    b[8] = b8q.shift(2)
    return b, b8q
def E(Fd, m, J, Z):
    b, _ = coeffs(Fd, m, J, Z); return sum((A[i] * b[i] for i in range(8, 19)), Ser.const(Fd, m, -1))
def G(Fd, m, J, Z, W):
    """root equation at scaled point W (a Ser)"""
    b, b8q = coeffs(Fd, m, J, Z); q = Ser.const(Fd, m, 1).shift(2)
    fr = (Ser.const(Fd, m, 20) - q * W) * (Ser.const(Fd, m, 20) - q).inv()
    tot = A[8] * b8q * (Ser.const(Fd, m, 1) - W ** 11 * fr)
    for i in range(9, 19):
        tot = tot + A[i] * b[i] * q ** (i - 9) * (W ** (i - 8) - W ** 11 * fr)
    return tot
