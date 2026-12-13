import subprocess, sympy as sp
from low17 import system
eqs, vars_, H, D, a = system(10, 7, False)
src = ("option(redSB); ring R = 17,(x8,x9,w),lp; ideal I = " + ",".join(str(sp.expand(e)).replace("**", "^") for e in eqs)
       + "; ideal G = std(I); print(vdim(G)); print(size(G)); int n; for(n=1;n<=size(G);n++){print(\"GEN\"); print(G[n]);} "
       "list fa = factorize(G[1]); print(\"FAC\"); for(n=2;n<=size(fa[1]);n++){print(\"F\"); print(fa[2][n]); print(fa[1][n]);} quit;")
out = subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=1500).stdout
open("r10pts.out", "w").write(out)
print(out[:300]); print([l for l in out.split("GEN")[1:3]][1][:300] if out.count("GEN") > 1 else "")
facs = out.split("FAC")[1].split("F\n")[1:]
print("factors (mult, degree):", sorted((int(f.split()[0]), sp.Poly(sp.sympify(f.split("\n", 1)[1].replace("^", "**")), sp.Symbol("w")).degree()) for f in facs))
