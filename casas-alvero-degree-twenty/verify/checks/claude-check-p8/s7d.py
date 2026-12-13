"""Pivot 8 at 19: enumerate F19 points of the s7c system; factor msolve's eliminating polynomial. Claude 2026-12-12."""
import itertools, sympy as sp
from s7b import low, G0eqs, X, s, w
xs, eqs, H, D, a = low(8, False)
G = [sp.lambdify((s, X[9], X[10], X[11]), e.subs(w, 0)) for e in G0eqs(xs, H)]
L = [sp.lambdify((X[9], X[10], X[11]), e) for e in eqs if not e.has(w)]
Df = sp.lambdify((X[9], X[10], X[11]), D)
pts = []
for x9, x10, x11 in itertools.product(range(19), repeat=3):
    if Df(x9, x10, x11) % 19 == 0 or any(f(x9, x10, x11) % 19 for f in L): continue
    for sv in range(19):
        if all(g(sv, x9, x10, x11) % 19 == 0 for g in G): pts.append((x9, x10, x11, sv))
print(len(pts), "F19 points (x9,x10,x11,s):", pts)
A = sp.Symbol("A")
c = [18, 6, 11, 16, 12, 18, 10, 10, 5, 7, 1]
import flint  # sympy's modular factor_list fails with python-flint ground types (2026-12-13); factor with FLINT
fac = flint.nmod_poly(c, 19).factor()
print("elim factor over F19:", fac)
assert len(pts) == 10 and all(f.degree() == 1 and e == 1 for f, e in fac[1]) and len(fac[1]) == 10, "expected ten F19 points"
