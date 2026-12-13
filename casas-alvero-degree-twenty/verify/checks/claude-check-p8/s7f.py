"""PROOF8 Section 7, d > t, deep table at 19, rebuilt from the definitions (not from Codex's deep19).
Witnesses y8 = y10 = q, y9 = qU, y11 = qW, y14 = qX, y18 = qY; y_k = 1 (centroid) for k in J; b20 = 1, b19 = -1.
Equations: F(z) = g(qz)/(19 q^4) = A(z) + q^7 z^11 (qz - 20)/19 at every distinct nonzero scaled witness; E = f(1)/19.
By simplicity of the roots 0, 1, -1, 3, 4 of P = zH mod 19, residue 0 means exactly 0, residues 1, -1, 3 mean equality
with Z8, W, U, and only residue 4 is a new unknown. Solve by fixed-point iteration with the reduced Jacobian. Claude 2026-12-12."""
from fractions import Fraction as Fr
from math import comb
from itertools import product
import sympy as sp
J = {12, 13, 15, 16, 17}; p = 19; N = 5; M = p ** N
def beta(Z, q):
    b = {20: Fr(1), 19: Fr(-1)}
    for k in range(18, 7, -1):
        b[k] = -sum(comb(20 - k, i - k) * b[i] * (1 if k in J else Z[k] ** (i - k) * q ** (max(0, i - 12) - max(0, k - 12)))
                    for i in range(k + 1, 21))
    return b
def F(b, q, z): return sum(Fr(comb(20, i), 19) * b[i] * q ** max(0, i - 12) * z ** (i - 8) for i in range(8, 19)) + Fr(q ** 7, 19) * z ** 11 * (q * z - 20)
def E(b, q): return -1 + sum(Fr(comb(20, i), 19) * b[i] * q ** max(0, 12 - i) for i in range(8, 19))
def setup(rx, ry, v):
    U, W, q = v[0], v[1], v[2]; new = iter(v[3:])
    lab = {}
    def wit(r):
        if r == 0: return 0
        if r == 1: return 1
        if r == -1: return W
        if r == 3: return U
        if 4 not in lab: lab[4] = next(new)
        return lab[4]
    X, Y = wit(rx), wit(ry)
    Z = {8: 1, 9: U, 10: 1, 11: W, 14: X, 18: Y}
    pts = [1, U, W] + ([lab[4]] if 4 in lab else [])
    return Z, q, pts
def system(rx, ry, v):
    Z, q, pts = setup(rx, ry, v); b = beta(Z, q)
    return [F(b, q, z) for z in pts], E(b, q)
s_ = sp.symbols("U W q X4")
def jac0(rx, ry, nv):
    vs = list(s_[:nv]); Z, q, pts = setup(rx, ry, vs); b = beta(Z, q)
    b = {k: sp.nsimplify(sp.expand(sp.sympify(str(val)))) for k, val in b.items()} if False else None
    return vs
def residues_jac(rx, ry, v0, nv):
    # reduced Jacobian by exact integer differences of step p at the current approximation, as a matrix over F19
    f0, _ = system(rx, ry, v0); cols = []
    for i in range(nv):
        v = list(v0); v[i] += p; f1, _ = system(rx, ry, v)
        cols.append([int((a - c) / p) % p for a, c in zip(f1, f0)])
    return sp.Matrix(nv, nv, lambda r, c: cols[c][r])
for rx, ry in product([0, 1, -1, 3, 4], repeat=2):
    nv = 3 + (4 in (rx, ry))
    v = [3, -1, 0] + ([4] if nv == 4 else [])
    f0, _ = system(rx, ry, v)
    assert all(x.denominator == 1 and x.numerator % p == 0 for x in f0), (rx, ry, f0)
    Jm = residues_jac(rx, ry, v, nv); det = int(Jm.det()) % p
    assert det, (rx, ry, "singular reduced Jacobian")
    Ji = Jm.inv_mod(p)
    for _ in range(N + 2):
        f, _ = system(rx, ry, v)
        fv = sp.Matrix([int(x) % M for x in f])
        v = [(a - int(c)) % M for a, c in zip(v, Ji * fv)]
    f, e = system(rx, ry, v)
    assert all(int(x) % p ** (N - 1) == 0 for x in f)
    e = int(e) % p ** 3
    tag = f"E = 19^2*{e // 361 % 19} mod 19^3" if e % 361 == 0 else f"E != 0 mod 19^2 (E mod 361 = {e % 361})"
    print((rx, ry), "det", det, "U,W,q mod 19^3 =", [x % 6859 for x in v[:3]], tag)
