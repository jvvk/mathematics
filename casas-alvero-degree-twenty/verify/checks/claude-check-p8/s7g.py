"""PROOF8 Section 7, d = t: root multiplicities of P = zH for the ten exceptional tuples. Claude 2026-12-12."""
import flint, sympy as sp
from s7b import low, X, zs
T = [(0, 7, 1, 6), (0, 13, 0, 5), (0, 13, 0, 13), (0, 14, 0, 1), (0, 14, 0, 14), (1, 0, 1, 0), (10, 1, 0, 1), (11, 11, 11, 3), (11, 11, 11, 9), (18, 1, 17, 1)]
xs, eqs, H, D, a = low(8, False)
for x9, x10, x11, s in T:
    Hs = sp.Poly(sp.expand(zs * H.subs({X[9]: x9, X[10]: x10, X[11]: x11})), zs)
    P = flint.nmod_poly([int(c) % 19 for c in reversed(Hs.all_coeffs())], 19)
    res = [1, x9, x10, x11, (x11 + s) % 19, (x11 + 3 * s) % 19]
    mult = {r: next((m for f, m in P.factor()[1] if f.degree() == 1 and int(f[0]) % 19 == (-r) % 19), 0) for r in set(res)}
    print((x9, x10, x11, s), "residues (8,9,10,11,14,18):", res, "mult in zH:", mult)
