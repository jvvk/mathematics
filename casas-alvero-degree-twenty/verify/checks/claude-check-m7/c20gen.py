"""Check 20, generic pattern (x8, x9, x10) = (v1, v2, v3) all distinct, not 0 or 1, at p = 19, r = 11, pivot 7,
D != 0 (Claude 2026-12-13). Singular (compparts.py) timed out at 3000 s; here msolve over F19 computes the
parametrization of the saturated ideal (t * v1 v2 v3 (v_i - 1)(v_i - v_j) - 1 = 0), and flint factors the
eliminating polynomial over F19 (degrees = Galois orbits). Writes c20gen.ms and c20gen.out (into $CHECK_SIDE_DIR when set)."""
import json, subprocess
import sympy as sp
from low7 import Hpoly, z
from compparts_lib import divdiff
P = 19
v1, v2, v3, w, t = sp.symbols("v1 v2 v3 w t")
vs = [v1, v2, v3]
h, D, a = Hpoly(11, {7: sp.Integer(1), 8: v1, 9: v2, 10: v3})
H = sp.expand(h - D * z**12)
dd = divdiff(H, [sp.Integer(1)] + vs)
assert dd[0] == 0
sat = sp.expand(v1 * v2 * v3 * sp.prod([v - 1 for v in vs]) * (v2 - v1) * (v3 - v1) * (v3 - v2))
eqs = dd[1:] + [sp.expand(w * D - 1), sp.expand(t * sat - 1)]
import ast, os, re, sys
from flint import nmod_poly
SIDE = os.environ.get("CHECK_SIDE_DIR", ".")  # goldcheck runs write their side files to a temp dir
MS, OUT = os.path.join(SIDE, "c20gen.ms"), os.path.join(SIDE, "c20gen.out")
with open(MS, "w") as fh:
    fh.write("v1,v2,v3,w,t\n19\n" + ",\n".join(str(sp.Poly(e, v1, v2, v3, w, t, modulus=P).as_expr()).replace("**", "^") for e in eqs) + "\n")
print("degrees", [sp.Poly(e, v1, v2, v3, w, t).total_degree() for e in eqs], flush=True)
r = subprocess.run(["msolve", "-v", "1", "-t", "4", "-P", "1", "-f", MS, "-o", OUT], capture_output=True, text=True, timeout=3300)
print(r.stdout[-1500:], r.stderr[-1500:], flush=True)


def parametrization(text):
    """Parse msolve's -P 1 output completely; None unless it is a well-formed rational parametrization over F19
    in the five variables: eliminating polynomial [n, c_0..c_n] with nonzero leading coefficient and no repeated
    root (gcd with its derivative is 1), denominator [d, c_0..c_d] with d < n and nonzero leading coefficient,
    and exactly four parametrizing polynomials [[d, c_0..c_d]] with d < n; every coefficient an integer in 0..18;
    the separating form is five such integers, not all zero, and the denominator is coprime to E (fix round 5).
    Fix rounds 3 and 4: truncated or malformed output is a CRASH, never a FAIL."""
    def poly(x, bound):  # [d, coeffs] with len d + 1, leading coefficient nonzero, d < bound
        ok = (isinstance(x, list) and len(x) == 2 and isinstance(x[0], int) and isinstance(x[1], list)
              and 0 <= x[0] < bound and len(x[1]) == x[0] + 1
              and all(isinstance(c, int) and 0 <= c < 19 for c in x[1]) and x[1][-1] != 0)
        return x[1] if ok else None
    try:
        t = text.strip()
        if not t.endswith(":"):
            return None
        L = ast.literal_eval(t[:-1])
        if not (isinstance(L, list) and len(L) == 2 and L[0] == 0 and len(L[1]) == 6):
            return None
        p, nv, n, names, sep, body = L[1]
        if (p, nv, names) != (19, 5, ["v1", "v2", "v3", "w", "t"]) or not isinstance(n, int) or n < 1:
            return None
        if not (isinstance(sep, list) and len(sep) == 5 and all(isinstance(c, int) and 0 <= c < 19 for c in sep)
                and any(sep)):  # the separating linear form: five coefficients, not all zero
            return None
        if not (isinstance(body, list) and len(body) == 2 and body[0] == 1 and len(body[1]) == 3):
            return None
        el, den, pars = body[1]
        e = poly(el, n + 1)
        if e is None or el[0] != n or poly(den, n) is None:
            return None
        if not (isinstance(pars, list) and len(pars) == 4
                and all(isinstance(q, list) and len(q) == 1 and poly(q[0], n) is not None for q in pars)):
            return None
        E = nmod_poly(e, 19)
        if E.gcd(E.derivative()).degree() != 0:
            return None
        if E.gcd(nmod_poly(den[1], 19)).degree() != 0:  # fix round 5: the denominator must be a unit modulo E
            return None
        return n
    except (ValueError, SyntaxError, TypeError, IndexError, MemoryError, RecursionError):
        return None


npts = parametrization(open(OUT).read()) if r.returncode == 0 and os.path.exists(OUT) else None
if npts is None:
    print("CRASH: msolve exit", r.returncode, "or malformed or truncated parametrization")
    sys.exit(3)
print("points:", npts, "msolve exit", r.returncode)
same = open(OUT).read() == open("c20gen_golden.out").read()  # the whole parametrization, not only the count
print("parametrization identical to c20gen_golden.out:", same)
if not (npts == 1339 and same):
    print("FAIL: parametrization differs from the control")
    sys.exit(1)
