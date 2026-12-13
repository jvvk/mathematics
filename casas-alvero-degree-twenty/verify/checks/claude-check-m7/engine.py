"""Claude's engine for multiplicity m at 0 in degree 20, centroid 1 at 19 (generalises claude-check-p8/p8engine.py). 2026-12-12."""
from math import comb, lcm
import flint
P = 19
def setup(m):
    A = {i: comb(20, i) // P for i in range(m, 19)}
    return A, list(range(m, 19))
def Epoly(J, m):
    A, K = setup(m)
    V = [k for k in K if k not in J]; pos = {k: n for n, k in enumerate(V)}; z = (0,) * len(V)
    b = {20: {z: 1}, 19: {z: P - 1}}
    for k in range(18, m - 1, -1):
        acc = {}
        for i in range(k + 1, 21):
            c = comb(20 - k, i - k)
            for mono, v in b[i].items():
                if k in J: m2 = mono
                else:
                    m2 = list(mono); m2[pos[k]] += i - k; m2 = tuple(m2)
                acc[m2] = (acc.get(m2, 0) - c * v) % P
        b[k] = {mm: v for mm, v in acc.items() if v}
    E = {z: (P - 1)}
    for i in range(m, 19):
        for mm, v in b[i].items(): E[mm] = (E.get(mm, 0) + A[i] * v) % P
    return V, {mm: v for mm, v in E.items() if v}
def Eint_const(J, m):
    B = {i: 0 for i in range(m, 21)}; B[20] = 1; B[19] = -1
    for j in sorted(J, reverse=True): B[j] = -sum(comb(20 - j, i - j) * B[i] for i in range(j + 1, 21))
    S = sum(comb(20, i) * B[i] for i in range(m, 21)); assert S % 361 == 0
    return S // 361, B
def split_degree(coeffs):
    R = flint.fmpz_mod_poly_ctx(P); f = R([c % P for c in coeffs]); d = 1
    for g, e in f.factor()[1]: d = lcm(d, g.degree())
    return d
class Field:
    def __init__(self, k):
        self.k = k; self.F = flint.fq_default_ctx(P, k); self.PR = flint.fq_default_poly_ctx(self.F)
    def poly(self, coeffs):
        x = self.PR.gen(); return sum(((self.F(c) if isinstance(c, int) else c) * x ** i for i, c in enumerate(coeffs)), self.PR(0))
    def roots(self, coeffs): return self.poly(coeffs).roots()
