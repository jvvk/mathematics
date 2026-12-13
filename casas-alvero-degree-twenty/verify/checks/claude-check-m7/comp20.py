"""Checks 20-22 step 1: prime components (Galois orbits) of the pivot-7 system at r = 11 (Claude 2026-12-13).
Equations: x_k H(x_k) = 0 (k = 8, 9, 10), w D = 1 (d = t), H = h - D z^12 from low7.Hpoly(11). Singular minAssGTZ over
F19, then a lex basis of each component in (w, x10, x9, x8)."""
import subprocess, sympy as sp
from low7 import Hpoly, X, z
xs = {7: sp.Integer(1), 8: X[8], 9: X[9], 10: X[10]}
h, D, a = Hpoly(11, xs); H = sp.expand(h - D * z ** 12)
w = sp.Symbol("w")
eqs = [sp.expand(X[k] * H.subs(z, X[k])) for k in (8, 9, 10)] + [sp.expand(w * D - 1)]
src = ("ring R = 19,(w,x10,x9,x8),dp; ideal I = " + ",".join(str(e).replace("**", "^") for e in eqs) +
       "; LIB \"primdec.lib\"; list L = minAssGTZ(I); int n; ring S = 19,(w,x10,x9,x8),lp; list L2 = imap(R, L);"
       " for(n=1;n<=size(L2);n++){ideal G = std(L2[n]); print(\"COMP\"); print(vdim(G)); print(G);} quit;")
out = subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=6000).stdout
open("comp20.out", "w").write(out)
blocks = out.split("COMP")[1:]
ds = sorted(int(b.split()[0]) for b in blocks)
print("components:", len(blocks), " sum of vdims:", sum(ds)); print("degrees:", ds)
