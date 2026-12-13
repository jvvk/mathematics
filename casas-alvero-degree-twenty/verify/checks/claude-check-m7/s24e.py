"""Check 24 later pivots at r = 12 (Claude 2026-12-13): pivot 9 with a9 = 0 added; pivot 10 D != 0, P'(x11) = 0 points."""
import sympy as sp
from low17 import system, sing, X, z
eqs, vars_, H, D, a = system(12, 9, False)
dP = sp.expand(sp.diff(sp.expand(z * H), z).subs(z, X[11]))
print("pivot 9, D != 0, P'(x11) = 0, a9 = 0:", sing(eqs + [dP, a[9]], vars_)[:300])
eqs, vars_, H, D, a = system(12, 10, False)
dP = sp.expand(sp.diff(sp.expand(z * H), z).subs(z, X[11]))
print("pivot 10, D != 0, P'(x11) = 0, x11 != 0 (saturated by t*x11 - 1):", sing(eqs + [dP, sp.Symbol("t") * X[11] - 1], vars_ + ["t"])[:300])
print("pivot 10, D != 0, P'(x11) = 0, x11 = 0:", sing(eqs + [dP, X[11]], vars_)[:300])
