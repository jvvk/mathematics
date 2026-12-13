"""Claude's own engine for the PROOF9 higher-order tests (2026-12-12). Truncated power series in T over GF(19^k).
Model (degree 20, multiplicity 9 at 0, centroid c = 1 at p = 19): b20 = 1, b19 = -1, b_k = -sum_{i>k} C(20-k,i-k) b_i Y_k^(i-k)
for 9 <= k <= 18, with Y_k = 1 on J and Y_k = T*Z_k (a series) off J.  E(Y) = -1 + sum A_i b_i  (= f(1)/19, A_i = C(20,i)/19).
Root equation with the unit lambda = q^(19-r)/19 eliminated through the known root Z = 1 (y_9 = q):
  Gt(Z) = sum_{i=9}^{18} A_i b_i T^(i-9) (Z^(i-9) - Z^10 (20 - T Z)/(20 - T)) ... valid when r = 10 (lambda = q^9/19)."""
from math import comb
import flint

class Field:
    def __init__(self, k):
        self.k = k; self.F = flint.fq_default_ctx(19, k); self.P = flint.fq_default_poly_ctx(self.F)
    def el(self, n): return self.F(n % 19)
    def roots(self, coeffs):
        """roots in this field of the integer polynomial sum coeffs[i] z^i (with multiplicity)"""
        x = self.P.gen(); f = sum((self.F(c % 19) * x ** i for i, c in enumerate(coeffs)), self.P(0))
        return f.roots()

def split_degree(coeffs):
    """degree of the splitting field over F19 of an integer polynomial"""
    from math import lcm
    R = flint.fmpz_mod_poly_ctx(19)
    f = R([c % 19 for c in coeffs]); d = 1
    for g, e in f.factor()[1]: d = lcm(d, g.degree())
    return d

class Ser:
    def __init__(self, Fd, m, c=None):
        self.Fd, self.m = Fd, m; self.c = (list(c) + [Fd.el(0)] * m)[:m] if c is not None else [Fd.el(0)] * m
    @staticmethod
    def const(Fd, m, a): s = Ser(Fd, m); s.c[0] = a if not isinstance(a, int) else Fd.el(a); return s
    def __add__(s, o):
        o = o if isinstance(o, Ser) else Ser.const(s.Fd, s.m, o); return Ser(s.Fd, s.m, [a + b for a, b in zip(s.c, o.c)])
    __radd__ = __add__
    def __neg__(s): return Ser(s.Fd, s.m, [-a for a in s.c])
    def __sub__(s, o): return s + (-o if isinstance(o, Ser) else Ser.const(s.Fd, s.m, o) * -1)
    def __mul__(s, o):
        if not isinstance(o, Ser):
            o = o if not isinstance(o, int) else s.Fd.el(o); return Ser(s.Fd, s.m, [a * o for a in s.c])
        r = [s.Fd.el(0)] * s.m
        for i, a in enumerate(s.c):
            if a == 0: continue
            for j in range(s.m - i): r[i + j] += a * o.c[j]
        return Ser(s.Fd, s.m, r)
    __rmul__ = __mul__
    def __pow__(s, n):
        r = Ser.const(s.Fd, s.m, 1)
        for _ in range(n): r = r * s
        return r
    def shift(s, k):  # multiply by T^k
        return Ser(s.Fd, s.m, [s.Fd.el(0)] * k + s.c[: s.m - k])
    def inv(s):
        a0 = s.c[0]; assert a0 != 0; r = [s.Fd.el(0)] * s.m; r[0] = a0 ** -1
        for n in range(1, s.m): r[n] = -r[0] * sum((s.c[k] * r[n - k] for k in range(1, n + 1)), s.Fd.el(0))
        return Ser(s.Fd, s.m, r)
    def val(s):
        return next((i for i, a in enumerate(s.c) if a != 0), None)

A = {i: comb(20, i) // 19 for i in range(9, 19)}

def coeffs(Fd, m, J, Y):
    """Y: dict k -> Ser (the witness y_k = T*Z_k), for k in K \\ J; missing = 0."""
    one = Ser.const(Fd, m, 1)
    b = {20: one, 19: -one}
    for k in range(18, 8, -1):
        y = one if k in J else Y.get(k, Ser(Fd, m))
        b[k] = -sum((comb(20 - k, i - k) * b[i] * y ** (i - k) for i in range(k + 1, 21)), Ser(Fd, m))
    return b

def E(Fd, m, J, Y):
    b = coeffs(Fd, m, J, Y)
    return sum((A[i] * b[i] for i in range(9, 19)), Ser.const(Fd, m, -1))

def lin(Fd, z, k): return Ser(Fd, 99, [Fd.el(0), z])  # helper unused
