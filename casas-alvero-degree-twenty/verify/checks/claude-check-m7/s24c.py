"""Check 24 pivot 7 at r = 12 via msolve (Claude 2026-12-13): low ideal with D = 0, or D != 0 and P'(x11) = 0.
Writes s24c_<case>.ms and runs msolve over F17 (parametrization: eliminating polynomial and its degree)."""
import subprocess
import sympy as sp
from low17 import system, X, z

for Dzero in (True, False):
    eqs, vars_, H, D, a = system(12, 7, Dzero)
    if not Dzero:
        eqs = eqs + [sp.expand(sp.diff(sp.expand(z * H), z).subs(z, X[11]))]
    name = "D0" if Dzero else "dP"
    with open(f"s24c_{name}.ms", "w") as fh:
        fh.write(",".join(vars_) + "\n17\n" + ",\n".join(str(sp.Poly(sp.expand(e), *[sp.Symbol(v) for v in vars_], modulus=17).as_expr()).replace("**", "^") for e in eqs) + "\n")
    r = subprocess.run(["msolve", "-v", "1", "-f", f"s24c_{name}.ms", "-o", f"s24c_{name}.out"], capture_output=True, text=True, timeout=3000)
    print(name, r.stdout[-600:], r.stderr[-300:], flush=True)
    print(open(f"s24c_{name}.out").read()[:1500], flush=True)
