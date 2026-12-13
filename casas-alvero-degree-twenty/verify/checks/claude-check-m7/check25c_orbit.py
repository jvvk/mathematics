"""Check 25, quadratic orbit (u,2u,2u,u), u^2+4u-2 = 0: the E test forces x15 = x11 + C/(6R); test it against zH."""
import sympy as sp
import check25c as C
from low17 import hpoly, z
u, P = C.u, 17
h, D, a = hpoly(12, {7: sp.Integer(1), 8: u, 9: 2 * u, 10: 2 * u, 11: u})
R = 6 * u + 1  # from check25c.out
for idx, Cc in (("i12", 12), ("i2", 16)):
    s, _, g = sp.gcdex(sp.Poly(C.red(6 * R, P), u, modulus=P), sp.Poly(C.MU, u, modulus=P))
    inv = C.red(s.as_expr() * pow(int(g.LC()), -1, P), P)
    assert C.red(inv * 6 * R, P) == 1
    x15 = C.red(u + Cc * inv, P)
    print(idx, "x15 =", x15, " zH(x15) =", C.red(sp.expand(z * h).subs(z, x15), P))
