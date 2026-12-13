"""PROOF9 Section 2, Claude's own formulation (2026-12-12).
Case d > t (D = 0): unknown residues X_9..X_{r-1}; a_r = 1, a_k = -sum_{i=k+1}^r C(20-k,i-k) a_i X_k^(i-k);
h(z) = sum_{i=9}^r A_i a_i z^(i-9), A_i = C(20,i)/19.  Need: no X with some X_i != 0 and h(X_i) = 0 whenever X_i != 0.
Certified by Singular std over F_19 for every nonempty support I (saturation by prod X_i via auxiliary variable)."""
from math import comb
from itertools import combinations
import subprocess, sys
from sympy import symbols, expand, Poly
OUT = []
for r in (10, 11, 12):
    X = {i: symbols(f"X{i}") for i in range(9, r)}
    z = symbols("z")
    a = {r: 1}
    for k in range(r - 1, 8, -1):
        a[k] = expand(-sum(comb(20 - k, i - k) * a[i] * X[k] ** (i - k) for i in range(k + 1, r + 1)))
    h = expand(sum((comb(20, i) // 19) * a[i] * z ** (i - 9) for i in range(9, r + 1)))
    assert (comb(20, r) // 19) % 19 != 0
    for m in range(1, r - 8):
        for I in combinations(range(9, r), m):
            eqs = [str(expand(h.subs(z, X[i]))) for i in I] + [f"X{i}" for i in range(9, r) if i not in I]
            eqs.append("T*" + "*".join(f"X{i}" for i in I) + "-1")
            vars_ = ",".join([f"X{i}" for i in range(9, r)] + ["T"])
            code = f"ring R=19,({vars_}),dp; ideal I={','.join(eqs)}; ideal G=std(I); print(size(G)==1 && G[1]==1); quit;"
            res = subprocess.run(["Singular", "-q"], input=code, capture_output=True, text=True, timeout=300).stdout.strip()
            OUT.append((r, I, res)); print(r, I, "EMPTY" if res == "1" else "NONEMPTY:" + res, flush=True)
bad = [o for o in OUT if o[2] != "1"]
print("non-empty supports:", bad)
sys.exit(1 if bad else 0)
