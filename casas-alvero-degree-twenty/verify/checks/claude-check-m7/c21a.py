"""Check 21 step 0 (Claude 2026-12-13): the D = 0 entries at 19, r = 11, pivot 7: labels x8, x9, x10 with
x_k h(x_k) = 0, D = h(1) = 0, x10 != 0 (Singular, radical, lex). Codex: sole tuple (1,1,0,1), h = 15+16z+2z^3+5z^4."""
import subprocess
import sympy as sp
from low7 import Hpoly, z
x8, x9, x10, s = sp.symbols("x8 x9 x10 s")
h, D, a = Hpoly(11, {7: sp.Integer(1), 8: x8, 9: x9, 10: x10})
eqs = [sp.expand(x * h.subs(z, x)) for x in (x8, x9, x10)] + [D, sp.expand(s * x10 - 1)]
src = ("LIB \"primdec.lib\"; option(redSB); ring R = 19,(x8,x9,x10,s),dp; ideal I = "
       + ",".join(str(e).replace("**", "^") for e in eqs)
       + "; ideal G = std(radical(std(I))); print(vdim(G)); ring S = 19,(s,x10,x9,x8),lp; ideal L = fglm(R, G); print(L); quit;")
print(subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=1200).stdout)
hp = sp.Poly(sp.expand(h.subs({x8: 1, x9: 0, x10: 1})), z, modulus=19)
print("h at (1,0,1):", hp.as_expr(), " h(1) =", hp.eval(1) % 19, " h'(1) =", hp.diff(z).eval(1) % 19, " h(0) =", hp.eval(0) % 19)
