"""PROOF8 Section 6, special row I = {12,13,14,16} (r = 12, t = 1/5) at 17. Claude 2026-12-12.
Low systems per pivot j, d = t (D != 0 via w*D - 1) and d > t (D = 0); radical-membership tests with Singular std."""
from math import comb
import re, subprocess, sympy as sp
A17 = {i: comb(20, i) // 17 for i in range(8, 17)}
X = {i: sp.Symbol(f"x{i}") for i in range(8, 12)}; zs, w, T = sp.symbols("z w T")
def low(j, Dzero):
    xs = {i: (sp.Integer(0) if i < j else sp.Integer(1) if i == j else X[i]) for i in range(8, 12)}
    a = {12: sp.Integer(1)}
    for k in range(11, 7, -1): a[k] = sp.expand(-sum(comb(20 - k, i - k) * a[i] * xs[k] ** (i - k) for i in range(k + 1, 13)))
    h = sp.expand(sum(A17[i] * a[i] * zs ** (i - 8) for i in range(8, 13)))
    D = sp.expand(h.subs(zs, 1)); H = sp.expand(h - (0 if Dzero else D) * zs ** 9)
    eqs = [sp.expand(xs[i] * H.subs(zs, xs[i])) for i in range(j + 1, 12)]
    if j > 8: eqs.append(a[9])
    eqs.append(D if Dzero else sp.expand(w * D - 1))
    return [X[i] for i in range(j + 1, 12)], eqs, H, D, a
# Singular output validation (fix round 5): print(G) gives one polynomial per line, with a comma at the end of every
# line but the last; each must be a polynomial in the ring's own variables, so "garbage" or a bare dimension fails.
_SF = r"(?:\d+|[A-Za-z_]\w*(?:\^\d+)?)"
_ST = _SF + r"(?:\*" + _SF + r")*"
_SE = re.compile(r"-?" + _ST + r"(?:[+-]" + _ST + r")*")


def sing_poly(s, names):
    return _SE.fullmatch(s) is not None and set(re.findall(r"[A-Za-z_]\w*", s)) <= set(map(str, names))


def sing_basis(lines, names):
    n = len(lines)
    return n > 0 and all(ln.endswith(",") == (i < n - 1) and sing_poly(ln[:-1] if i < n - 1 else ln, names)
                         for i, ln in enumerate(lines))

def unit(vars_, eqs):
    vs = list(vars_) + [w, T]
    src = ("ring R = 17,(" + ",".join(map(str, vs)) + "),dp; option(redSB); ideal I = " +
           ",".join(str(e).replace("**", "^") for e in eqs) + "; ideal G = std(I); print(G); quit;")
    r = subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=900)
    o = r.stdout.strip()
    # Singular reports errors on stdout with exit 0, so the output's structure is checked too (fix round 4).
    if (r.returncode != 0 or r.stderr.strip() or not o or "?" in o or "error" in o.lower()
            or not sing_basis([ln.strip() for ln in o.splitlines()], vs)):
        raise RuntimeError(f"Singular failed (exit {r.returncode}): {o[:300]} {r.stderr[-300:]}")
    return o
def inrad(vars_, eqs, g):
    "g in radical(I) iff I + (1 - T g) is the unit ideal"
    return unit(vars_, eqs + [sp.expand(1 - T * g)]) == "1"
for Dzero in (False, True):
    for j in range(8, 12):
        V_, eqs, H, D, a = low(j, Dzero)
        tag = ("D=0" if Dzero else "d=t") + f" pivot {j}"
        if not V_:
            print(tag, "no free vars; eqs mod 17:", [sp.Poly(e, w, domain=sp.ZZ).set_modulus(17).as_expr() for e in eqs]); continue
        g = unit(V_, eqs)
        print(tag, "unit ideal" if g == "1" else "NOT unit:\n" + g[:600]); 
        if g == "1": continue
        x11 = X[11]; P = sp.expand(zs * H); dP = sp.expand(sp.diff(P, zs).subs(zs, x11))
        if not Dzero:
            gd = unit(V_, eqs + [dP])
            print("   + P'(x11): ", "unit (x11 simple)" if gd == "1" else "x11 in rad: %s ; a10 at x11=0: %s" % (inrad(V_, eqs + [dP], x11), a[10].subs(x11, 0) if 10 > j else None))
        else:
            for name, gg in [("x9", X[9]), ("x11", x11), ("x10^2+6", X[10] ** 2 + 6), ("x11+3", x11 + 3)]:
                if gg.free_symbols <= set(V_): print("   in radical:", name, inrad(V_, eqs, gg))
            if 10 >= j: print("   a10 =", sp.factor(a[10]), " at x11=-3 mod 17:", a[10].subs(x11, -3) % 17 if j == 10 else "")
            if j == 8: print("   H(0) =", sp.factor(H.subs(zs, 0)), "; H(0) in rad:", inrad(V_, eqs, H.subs(zs, 0)))
# pivot 11, d = t: x11 = 1 is the pivot; check it is a simple root of P = zH
V_, eqs, H, D, a = low(11, False)
P = sp.Poly(sp.expand(zs * H), zs, domain=sp.ZZ).set_modulus(17)
print("pivot 11 d=t: P mod 17 =", P.as_expr(), " P'(1) mod 17 =", P.diff(zs).eval(1))
