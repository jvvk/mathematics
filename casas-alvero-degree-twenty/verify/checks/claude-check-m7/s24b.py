"""Check 24 low analysis (Claude 2026-12-13): r = 12 at 17, pivot j, with either D = 0 (d > t) or D != 0 and
P'(x11) = 0 (P = zH): x11 (H(x11) + x11 H'(x11)) style condition written as P(x11) = P'(x11) = 0.
For pivot 11 (x11 = 1) the condition is P'(1) = 0. Inner endpoints e <= 11 with D' = 0 also listed."""
import sympy as sp
from low17 import system, sing, X, z

r = 12
import sys
# usage: s24b.py endpoints  (inner endpoints only; s24b_endpoints.out)
#        s24b.py 8,9,10,11  (later pivots; s24b_later.out). Pivot 7 low ideals: s24c.py (msolve), decoded by s24d.py.
MODE = sys.argv[1] if len(sys.argv) > 1 else "endpoints"
PIV = [] if MODE == "endpoints" else [int(x) for x in MODE.split(",")]
for e in (range(8, r) if MODE == "endpoints" else []):
    for j in range(7, e):
        eqs, vars_, H, D, a = system(e, j, True)
        print(f"inner endpoint {e} pivot {j} (D'=0): {sing(eqs, vars_)[:200]}", flush=True)
for j in PIV:
    for Dzero in (False, True):
        eqs, vars_, H, D, a = system(r, j, Dzero)
        x11 = X[11] if j < 11 else sp.Integer(1)
        Pz = sp.expand(z * H)
        dP = sp.expand(sp.diff(Pz, z).subs(z, x11))
        extra = [] if Dzero else [dP]
        res = sing(eqs + extra, vars_)
        print(f"r=12 pivot {j} {'D=0' if Dzero else 'D!=0, P_(x11)=0'}: a_j = {sp.factor(a[j]) if j > 7 else '-'} :: {res[:600]}", flush=True)
