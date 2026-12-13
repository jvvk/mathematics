"""PROOF8 Section 7, d > t branch (D = 0) at 19, r = 12, pivot 8: conclusions in the radical, and the two forms of H. Claude 2026-12-12."""
import sympy as sp, flint
from s7b import low, sing, X, zs
xs, eqs, H, D, a = low(8, True)
vs = [X[9], X[10], X[11]]
tail = ""
for c in ["x11*(x11+1)", "x10+x11", "x9+3*x11"]:
    tail += f"int N; for(N=1;N<=30;N++){{ if(reduce(({c})^N,G)==0){{print(\"{c} N=\"); print(N); break;}} }} kill N; "
print(sing(vs, eqs, "print(vdim(G)); " + tail))
for x11 in (0, -1):
    Hs = sp.Poly(sp.expand(H.subs({X[11]: x11, X[10]: -x11, X[9]: -3 * x11})), zs, modulus=19)
    print("x11 =", x11, "H =", Hs.monic().as_expr(), " factor:", flint.nmod_poly([int(c) % 19 for c in reversed(Hs.all_coeffs())], 19).factor())
