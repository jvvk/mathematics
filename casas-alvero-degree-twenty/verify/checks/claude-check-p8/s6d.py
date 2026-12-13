"""PROOF8 Section 6 special row: two-cluster expansion of f(1)/17 for I = {12,13,14,16}, indices 2 and 11. Claude 2026-12-12."""
import sympy as sp
exec(open("s6b.py").read().split("\nfor n, rows in ROWS.items():\n")[0])
I = [12, 13, 14, 16]
for n in (2, 11):
    J = REST[n][0]; labs = [(c0, s) for c0, s in LAB if all(s[i - 8] == c0 for i in J)]
    V, wt, E = Epoly(J, I, 12, 30)   # no weight cut that matters: degree <= 6 kept below
    print("index", n, "J", J, "V", V, "weights", wt, "first unit", first_unit(I))
    sy = {k: sp.Symbol(("d" if k in I else "y") + str(k)) for k in V}
    poly = sum(sp.Integer(c % 17) * sp.prod([sy[V[j]] ** e for j, e in enumerate(m)]) for m, c in E.items() if c % 17 and sum(m) <= 4)
    poly = sp.expand(poly)
    zc = [sy[k] for k in V if k not in I]; oc = [sy[k] for k in V if k in I]
    def part(P, deg_z, deg_o):
        return sp.Poly(sum(t for t in P.as_ordered_terms() if sp.Poly(t, *zc).total_degree() == deg_z and sp.Poly(t, *oc).total_degree() == deg_o) if P != 0 else 0, *(zc + oc), modulus=17).as_expr() if P != 0 else 0
    print("  E constant /17 integer check:", E.get((0,) * len(V), 0) % 17 == 0)
    print("  linear (zero cluster):", part(poly, 1, 0), "  linear (delta):", part(poly, 0, 1))
    print("  mixed quadratic:", part(poly, 1, 1), "  pure delta quadratic:", part(poly, 0, 2))
    y = {k: sy[k] for k in V if k not in I}
    s1 = sp.expand(poly.subs({o: 0 for o in oc}).subs(y[15], y[11]))
    def mod(e): return sp.Poly(e, *zc, modulus=17).as_expr() if e != 0 else 0
    def hom(e, d): return mod(sum(t for t in sp.expand(e).as_ordered_terms() if sp.Poly(t, *zc).total_degree() == d))
    print("  after y15=y11: deg1", hom(s1, 1), "| deg2 + (y10-y11)^2 ==", mod(sp.expand(hom(s1, 2) + (y[10]-y[11])**2)))
    s2 = sp.expand(s1.subs(y[10], y[11])); print("  after y10=y11: deg<=2", hom(s2, 1), hom(s2, 2), "| deg3 - 8(y9-y11)^3 ==", mod(sp.expand(hom(s2, 3) - 8*(y[9]-y[11])**3)))
    s3 = sp.expand(s2.subs(y[9], y[11])); print("  after y9=y11: deg<=3", hom(s3, 1), hom(s3, 2), hom(s3, 3), "| deg4 - (y8-y11)^4 ==", mod(sp.expand(hom(s3, 4) - (y[8]-y[11])**4)))
    ok = [s for c0, s in labs if s[10 - 8] == s[15 - 8]]
    print("  5-adic labels with s10 == s15:", len(ok), "of", len(labs))
    print("  pure delta quadratic coefficient list:", part(poly, 0, 2))
