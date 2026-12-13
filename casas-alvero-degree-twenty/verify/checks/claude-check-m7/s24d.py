"""Decode an msolve F_p parametrization (Claude 2026-12-13): elim(A) = 0, x_i = -p_i(A) / den(A); verify each point
satisfies the input system, and print the tuples over F_17^k."""
import ast, sys
import flint
import sympy as sp
P = 17
fn, msin = sys.argv[1], sys.argv[2]
txt = open(fn).read().strip().rstrip(":")
data = ast.literal_eval(txt)
ch, nv, deg, names, lin, par = data[1]
elim = par[1][0][1]
den = par[1][1][1]
nums = [q[0][1] for q in par[1][2]]
lines = open(msin).read().split("\n")
vars_ = lines[0].split(",")
eqs = [sp.sympify(l.rstrip(",").replace("^", "**")) for l in lines[2:] if l.strip()]
syms = [sp.Symbol(v) for v in vars_]
print("elim degree", len(elim) - 1, "num vars", nv, "names", names, "linear form", lin)
k = 1
R17 = flint.nmod_poly(elim, P)
fac = R17.factor()[1]
k = 1
for g, e in fac:
    from math import lcm
    k = lcm(k, g.degree())
F = flint.fq_default_ctx(P, k)
PR = flint.fq_default_poly_ctx(F)
rts = PR([F(c) for c in elim]).roots()
print("factor degrees", sorted(g.degree() for g, e in fac), "field 17^%d" % k, "roots", len(rts))
ev = lambda cs, A: sum((F(c) * A**i for i, c in enumerate(cs)), F(0))
for A, mu in rts:
    pt = [-ev(nm, A) / ev(den, A) for nm in nums]
    sub = dict(zip(syms, pt))
    ok = all(sum((F(int(c) % P) * sp.prod([pt[j] ** m for j, m in enumerate(mon)]) if False else None for mon, c in []), F(0)) == 0 for _ in [0])
    vals = []
    for e in eqs:
        pe = sp.Poly(e, *syms)
        tot = F(0)
        for mon, c in pe.terms():
            t = F(int(c) % P)
            for j, m in enumerate(mon):
                t *= pt[j] ** m
            tot += t
        vals.append(tot == 0)
    print("  point", [str(v) for v in pt], "satisfies system:", all(vals))
