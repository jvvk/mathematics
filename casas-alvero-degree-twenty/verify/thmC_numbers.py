"""Recompute every number displayed in the proof of the degree-8p^a theorem (Hasse derivatives in degree 8).
Independent of Codex's cubic.py and of Claude's s9_check.py (which used integer Groebner bases)."""
import sympy as sp

nums: list[int] = []  # every integer whose prime factors enter S, as computed below

x, u, v, b, c, B, C = sp.symbols("x u v b c B C")


def H(f, k):
    """Hasse derivative: coefficient of u^k in f(x + u)."""
    return sp.expand(sp.Poly(sp.expand(f.subs(x, x + u)), u).coeff_monomial(u**k))


def sylv(p, q):
    """Sylvester matrix of coefficient lists (leading first), formal degrees len-1."""
    m, n = len(p) - 1, len(q) - 1
    rows = [[0] * i + p + [0] * (n - 1 - i) for i in range(n)] + [[0] * i + q + [0] * (m - 1 - i) for i in range(m)]
    return sp.Matrix(rows)


# multiplicity 7
f7 = x**7 * (x - 1)
print("m=7: H7 =", H(f7, 7), "; at 0:", H(f7, 7).subs(x, 0), "; at 1:", H(f7, 7).subs(x, 1))
# multiplicity 6: order-6 witness scaled to 1
f6 = x**6 * (x - 1) * (x - v)
h6, h7 = H(f6, 6), H(f6, 7)
print("m=6: H6(1) =", sp.factor(h6.subs(x, 1)), "; H7 at 0,1,v:", [sp.expand(h7.subs(x, w)) for w in (0, 1, v)])
for w in (0, 1, v):
    M = sp.Matrix([[sp.Poly(e, v).coeff_monomial(v), sp.Poly(e, v).coeff_monomial(1)] for e in (h6.subs(x, 1), h7.subs(x, w))])
    nums.append(abs(int(M.det())))
    print("   det with H7 at", w, "=", M.det())
# multiplicity 5
f5 = sp.expand(x**5 * (x - 1) * (x**2 - B * x + C))
H5, H6, H7 = (H(f5, k) for k in (5, 6, 7))
print("m=5: H5(1) =", sp.factor(H5.subs(x, 1)), "; H6 =", sp.collect(H6, x), "; H7 =", H7)
Csub = 3 * B - 7
H6s = sp.expand(H6.subs(C, Csub))
# evaluation at a root t of t^2 - B t + C: reduce t^2 -> B t - C
t = sp.symbols("t")
red = sp.expand(sp.rem(sp.Poly(H6s.subs(x, t), t), sp.Poly(t**2 - B * t + Csub, t)).as_expr())
Acoef, Dcoef = sp.Poly(red, t).coeff_monomial(t), sp.Poly(red, t).coeff_monomial(1)
print("   H6 at 0, 1:", sp.expand(H6s.subs(x, 0)), ",", sp.expand(H6s.subs(x, 1)), "; at a root t:", sp.factor(Acoef), "* t +", sp.expand(Dcoef))
prod = sp.expand(Acoef**2 * Csub + Acoef * B * Dcoef + Dcoef**2)
for Bv, w in ((-1, 0), (7, 1)):
    assert H7.subs({x: w, B: Bv}) == 0
    vals = [H6s.subs({x: 0, B: Bv}), H6s.subs({x: 1, B: Bv}), prod.subs(B, Bv)]
    nums.extend(abs(int(z)) for z in vals)
    print(f"   H7 witnessed by {w}: B = {Bv}; |values| =", [abs(int(z)) for z in vals], [sp.factorint(abs(int(z))) for z in vals])
# H7 witnessed by b: 8b - 1 - B = 0, c = B - b, and C = bc = 3B - 7
Bb = 8 * b - 1
cb = Bb - b
g = sp.expand(b * cb - (3 * Bb - 7))
print("   H7 at b: c =", cb, "; g(b) =", g, "(paper: -7b^2 + 25b - 10, sign immaterial)")
exprs = [H6s.subs({B: Bb}).subs(x, 0), H6s.subs({B: Bb}).subs(x, 1),
         sp.expand(H6.subs({B: Bb, C: b * cb}).subs(x, b)), sp.expand(H6.subs({B: Bb, C: b * cb}).subs(x, cb))]
gp = sp.Poly(-g, b)
out = []
for e in exprs:
    e = sp.expand(e)
    er = sp.rem(sp.Poly(e, b), gp)  # reduce mod g for display only
    r = abs(int(sylv(sp.Poly(e, b).all_coeffs(), gp.all_coeffs()).det()))
    out.append((sp.expand(e), r, sp.factorint(r)))
for o in out:
    print("   ", o)
allp = set()
nums.extend(o[1] for o in out)
assert nums == [27, 21, 141, 11, 17, 72053, 21, 7, 48461, 2287, 2417, 19789, 35218981], nums  # the displayed values
for z in nums:
    allp |= set(sp.factorint(z))
allp |= {5}
print("primes (with the exception 5):", sorted(allp))
assert sorted(allp) == [3, 5, 7, 11, 17, 23, 43, 47, 149, 257, 2287, 2417, 33767, 72053]
print("PASS")
