"""PROOF8 Section 7, d = t, pivot 8 at 19 via msolve (F4). Reuses s7b.low/G0eqs. Claude 2026-12-12."""
import sympy as sp
from s7b import low, G0eqs, X, s, w
xs, eqs, H, D, a = low(8, False)
eqs += G0eqs(xs, H)
eqs = [sp.Poly(e, s, w, X[9], X[10], X[11], modulus=19).as_expr() for e in eqs]
eqs = [sp.expand(sp.Poly(e, s, w, X[9], X[10], X[11]).trunc(19).as_expr()) for e in eqs]
vs = [s, w, X[9], X[10], X[11]]
with open("p8.ms", "w") as f:
    f.write(",".join(map(str, vs)) + "\n19\n" + ",\n".join(str(e).replace("**", "^") for e in eqs) + "\n")
print(len(eqs), "equations; degrees", [sp.Poly(e, *vs).total_degree() for e in eqs])
