"""Checks 20-22 step 1, second route (Claude 2026-12-13): Galois orbits of the pivot-7 system at r = 11 via a
separating linear form. I = (x_k H(x_k), k = 8, 9, 10; w D - 1) over F19; L = x8 + 2 x9 + 5 x10 (w is a function of
the x's since D is). std in dp, vdim, fglm to lp with L last, factor the univariate in L, and for each factor
p the component std(I + p(L)) with its vdim and lex basis. Writes comp20b.out (COMP blocks as in comp20.out)."""
import subprocess, sympy as sp
from low7 import Hpoly, X, z
xs = {7: sp.Integer(1), 8: X[8], 9: X[9], 10: X[10]}
h, D, a = Hpoly(11, xs); H = sp.expand(h - D * z ** 12)
w = sp.Symbol("w")
eqs = [sp.expand(X[k] * H.subs(z, X[k])) for k in (8, 9, 10)] + [sp.expand(w * D - 1)]
src = ("option(redSB); ring R = 19,(w,x10,x9,x8,L),dp; ideal I = " + ",".join(str(e).replace("**", "^") for e in eqs) +
       ", L - x8 - 2*x9 - 5*x10; ideal G = std(I); print(\"VDIM\"); print(vdim(G));"
       " ring S = 19,(w,x10,x9,x8,L),lp; ideal G = fglm(R, G); poly u = G[1]; print(\"UNIDEG\"); print(deg(u));"
       " print(\"SQFREE\"); print(deg(gcd(u, diff(u, L))));"
       " list fa = factorize(u); int n; print(\"NFAC\"); print(size(fa[1]) - 1);"
       " for(n=2;n<=size(fa[1]);n++){ideal C = std(G + fa[1][n]); print(\"COMP\"); print(vdim(C)); print(fa[2][n]); print(C);}"
       " quit;")
out = subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=5400).stdout
open("comp20b.out", "w").write(out)
blocks = out.split("COMP")[1:]
print(out.split("NFAC")[0])
ds = sorted((int(b.split()[0]), int(b.split()[1])) for b in blocks if b.split()[0].isdigit())
print("components:", len(blocks), " sum of vdims:", sum(d for d, _ in ds)); print("(vdim, mult):", ds)
