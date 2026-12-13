"""PROOF8 Section 7 (index 12, J = {12,13,15,16,17}, r = 12 at 19): forms of E mod 19 and diagonals. Claude 2026-12-12."""
import sympy as sp, json
from p8engine import Epoly, Eint_const
J = (12, 13, 15, 16, 17)
D = json.load(open("s1.json")); KEPT = [(tuple(Jk), r) for Jk, r in D["kept"]]
REST = sorted([k for k in KEPT if k[1] not in (8, 9)], key=lambda k: (len(k[0]), k[0]))
print("REST[12] =", REST[12])
V, E = Epoly(J); y = {k: sp.Symbol(f"y{k}") for k in V}; Y = [y[k] for k in V]
poly = sp.expand(sum(c * sp.prod([y[V[j]] ** e for j, e in enumerate(m)]) for m, c in E.items() if sum(m) <= 5))
def mod(e): return sp.Poly(e, *Y, modulus=19).as_expr() if sp.expand(e) != 0 else 0
def hom(e, d): return mod(sum((t for t in sp.expand(e).as_ordered_terms() if sp.Poly(t, *Y).total_degree() == d), sp.Integer(0)))
print("V", V, " const", E.get((0,) * len(V)), " Eint const", Eint_const(J)[0] % 19)
print("linear:", hom(poly, 1), "  (PROOF8: 10y11 + 4y14 + 5y18)")
s1 = poly.subs({y[14]: y[11], y[18]: y[11]})
print("after y14=y18=y11: deg1", hom(s1, 1), "; deg2 + 2(y10-y11)^2 =", mod(sp.expand(hom(s1, 2) + 2 * (y[10] - y[11]) ** 2)))
s2 = s1.subs(y[10], y[11]); print("after y10=y11: deg1,2", hom(s2, 1), hom(s2, 2), "; deg3 - 6(y9-y11)^3 =", mod(sp.expand(hom(s2, 3) - 6 * (y[9] - y[11]) ** 3)))
s3 = s2.subs(y[9], y[11]); print("after y9=y11: deg<=3", hom(s3, 1), hom(s3, 2), hom(s3, 3), "; deg4 - 4(y8-y11)^4 =", mod(sp.expand(hom(s3, 4) - 4 * (y[8] - y[11]) ** 4)))
s4 = s3.subs(y[8], y[11]); print("all equal: deg<=4", [hom(s4, d) for d in (1, 2, 3, 4)], "; deg5:", hom(s4, 5))
