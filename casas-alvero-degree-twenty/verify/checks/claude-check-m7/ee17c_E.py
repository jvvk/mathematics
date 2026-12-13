"""Check 24 E tests (d), (e) for the repeated rows (Claude 2026-12-13). Forms of E from s17gen.Epoly (index 12 and 2:
near-zero parts identical). (d) y15 = y11, y10 the other root at the double residue: order 3d coefficient is the
weight-6 form at the residues (quadratic is -(y10-y11)^2 = O(q^4)). (e) all -8: order 4d coefficient
-(e10-e11)^2 + grad W6 . e + W8 at the diagonal (W6 = grad W6 = W8 = 0 on the diagonal required)."""
import sympy as sp
import s17gen as G17
P = 17
for name, J in (("i12", (12, 13, 14, 17, 18)), ("i2", (14, 17, 18))):
    I = [12, 13, 14, 16]
    V, wt, E = G17.Epoly(J, I, lambda k: 5 if k in I else 2, 10)
    ys = {k: sp.Symbol(f"y{k}") for k in V}
    W = lambda mm: sum(e * w for e, w in zip(mm, wt))
    form = lambda w: sp.expand(sum(c * sp.prod([ys[V[j]] ** e for j, e in enumerate(mm)]) for mm, c in E.items() if W(mm) == w))
    W2, W4, W6, W8 = (form(w) for w in (2, 4, 6, 8))
    md = lambda e: sp.Poly(e, *ys.values(), modulus=P).as_expr() if e != 0 else 0
    print(name, "W2 =", md(W2), "| W4(y15=y11) + (y10-y11)^2 mod 17:", md(sp.expand(W4.subs(ys[15], ys[11]) + (ys[10] - ys[11])**2)))
    for row in ((1, 0, 1, 1), (-6, -6, 1, 1), (-2, -2, 6, 6), (-8, -8, -8, -8)):
        x = dict(zip((8, 9, 10, 11), row)); x[7] = 1; x[15] = x[11]
        sub = {ys[k]: x[k] for k in ys if k in x}
        print(f"  {row}: W6 at residues = {int(W6.subs(sub).subs({s: 0 for s in ys.values()})) % P}")
    # (e) diagonal for all -8: slots 8..11, 15 equal t; check W6, grad W6, W8 vanish identically on the diagonal
    t = sp.Symbol("t")
    dg = {ys[k]: t for k in (8, 9, 10, 11, 15)}; dg[ys[7]] = 1
    others = {s: 0 for s in ys.values() if s not in dg}
    mt = lambda e: sp.Poly(sp.expand(e), t, modulus=P).as_expr()
    print("  diagonal: W6 =", mt(W6.subs(dg).subs(others)) , " grad W6 =", [mt(sp.diff(W6, ys[k]).subs(dg).subs(others)) for k in (8, 9, 10, 11, 15)], " W8 =", mt(W8.subs(dg).subs(others)))
    print("  (e) -(e10 - e11)^2 with corrections (11, 14):", (-(11 - 14) ** 2) % P)
