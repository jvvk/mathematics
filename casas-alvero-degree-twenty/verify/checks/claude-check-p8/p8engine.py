"""Claude's own engine for PROOF8 (degree 20, multiplicity 8 at 0, centroid 1 at p = 19). 2026-12-12.
E(Y) = f(1)/19 = -1 + sum_{i=8}^{18} A_i b_i, b by recursion with Y_k = 1 on J, a variable off J.
Polynomials: dict {exponent tuple over VARS: coeff mod 19}; built by monomial shifts only."""
from math import comb, lcm
import flint
P = 19
A = {i: comb(20, i) // P for i in range(8, 19)}
K = list(range(8, 19))

def Epoly(J):
    V = [k for k in K if k not in J]; pos = {k: n for n, k in enumerate(V)}; z = (0,) * len(V)
    b = {20: {z: 1}, 19: {z: P - 1}}
    for k in range(18, 7, -1):
        acc = {}
        for i in range(k + 1, 21):
            c = comb(20 - k, i - k)
            for mono, v in b[i].items():
                if k in J: m2 = mono
                else:
                    m2 = list(mono); m2[pos[k]] += i - k; m2 = tuple(m2)
                acc[m2] = (acc.get(m2, 0) - c * v) % P
        b[k] = {m: v for m, v in acc.items() if v}
    E = {z: (P - 1)}
    for i in range(8, 19):
        for m, v in b[i].items(): E[m] = (E.get(m, 0) + A[i] * v) % P
    return V, {m: v for m, v in E.items() if v}

def Eint_const(J):
    B = {i: 0 for i in range(8, 21)}; B[20] = 1; B[19] = -1
    for j in sorted(J, reverse=True): B[j] = -sum(comb(20 - j, i - j) * B[i] for i in range(j + 1, 21))
    S = sum(comb(20, i) * B[i] for i in range(8, 21)); assert S % 361 == 0
    return S // 361, B

def split_degree(coeffs):
    R = flint.fmpz_mod_poly_ctx(P); f = R([c % P for c in coeffs]); d = 1
    for g, e in f.factor()[1]: d = lcm(d, g.degree())
    return d

class Field:
    def __init__(self, k):
        self.F = flint.fq_default_ctx(P, k); self.PR = flint.fq_default_poly_ctx(self.F)
    def roots(self, coeffs):
        x = self.PR.gen(); f = sum((self.F(c % P) * x ** i for i, c in enumerate(coeffs)), self.PR(0))
        return f.roots()
