"""Check 16 step 1: prime components (Galois orbits) of the pivot-7 system at r = 10 (Claude 2026-12-13).
Equations: x8 H(x8) = x9 H(x9) = 0, w D = 1 (d = t), H = h - D z^12 from low7.Hpoly. Singular minAssGTZ over F19, then
a lex basis of each component in (w, x9, x8)."""
import subprocess, sympy as sp
from low7 import Hpoly, X, z
xs = {7: sp.Integer(1), 8: X[8], 9: X[9]}
h, D, a = Hpoly(10, xs); H = sp.expand(h - D * z ** 12)
w = sp.Symbol("w")
eqs = [sp.expand(X[8] * H.subs(z, X[8])), sp.expand(X[9] * H.subs(z, X[9])), sp.expand(w * D - 1)]
src = ("ring R = 19,(w,x9,x8),dp; ideal I = " + ",".join(str(e).replace("**", "^") for e in eqs) +
       "; LIB \"primdec.lib\"; list L = minAssGTZ(I); int n; ring S = 19,(w,x9,x8),lp; list L2 = imap(R, L);"
       " for(n=1;n<=size(L2);n++){ideal G = std(L2[n]); print(\"COMP\"); print(vdim(G)); print(G);} quit;")
out = subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=3000).stdout
open("comp16.out", "w").write(out)
blocks = out.split("COMP")[1:]
print("components:", len(blocks), " sum of vdims:", sum(int(b.split()[0]) for b in blocks))
for b in blocks: print("  vdim", b.split()[0], "|", " ".join(b.split()[1:])[:160])
print("H(z;x8,x9) =", sp.Poly(H, z).as_expr())
