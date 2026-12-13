"""Check 25 index 2 (J = {14,17,18}), (i) pivot-10 simplicity at 1; (ii) third row (-7,-2,-2,-2), d = 1:
facts for E/17 at valuation 1/2 (Claude 2026-12-13, own code).
(a) f around 1 with unit witnesses y12, y13, y16 = 1 + d12, 1 + d13, 1 + d16 (near-zero ones 0: they change the
    coefficients below only by O(17)): f'(1)/17, f''(1)/(2*17) mod 17 and their linear dependence on the d's;
    sum_{j>=3} f^(j)(1)/j! e^(j-1) mod 17 vs e^2 (1+e)^17.
(b) E = f(1)/17 by weight (displacement 1, near-zero 2, units of 1/2 valuation), through weight 3."""
from math import comb
import sympy as sp
import s17gen as G17
from low17 import hpoly, z
P = 17
# (i)
h, D, a = hpoly(12, {7: sp.Integer(0), 8: sp.Integer(0), 9: sp.Integer(0), 10: sp.Integer(1), 11: sp.Integer(-3)})
Hp = sp.Poly(h, z, modulus=P)
print("(i) pivot 10, x11 = -3: H mod 17 =", Hp.as_expr(), " H(1) =", Hp.eval(1), " H'(1) =", Hp.diff(z).eval(1), "(simple at 1)" if Hp.diff(z).eval(1) % P else "(NOT simple)")
# (a)
J = (14, 17, 18)
d = {k: sp.Symbol(f"d{k}") for k in (12, 13, 16)}
x, e = sp.symbols("x e")
b = {20: 1, 19: -1, 18: 1, 17: -1}
for k in range(16, 6, -1):
    yk = 1 if k in J else (1 + d[k] if k in d else 0)
    b[k] = sp.expand(-sum(comb(20 - k, i - k) * b[i] * sp.Integer(yk) ** (i - k) if not isinstance(yk, sp.Expr) else -0 for i in range(0)) )
    b[k] = sp.expand(-sum(comb(20 - k, i - k) * b[i] * sp.sympify(yk) ** (i - k) for i in range(k + 1, 21)))
f = sp.expand(sum(comb(20, i) * b[i] * x**i for i in range(7, 21)))
lin = lambda ex: {str(v): int(sp.expand(ex).coeff(v).subs({w: 0 for w in d.values()})) % P for v in d.values()}
f1 = sp.expand(sp.diff(f, x).subs(x, 1)); f2 = sp.expand(sp.diff(f, x, 2).subs(x, 1) / 2)
c0 = lambda ex: int(ex.subs({w: 0 for w in d.values()}))
print("(a) f'(1) at indicator:", c0(f1), "-> /17 mod 17 =", (c0(f1) // 17) % 17 if c0(f1) % 17 == 0 else "not div", "; linear d-coefficients mod 17^2:", {k: v for k, v in {str(w): int(f1.coeff(w).subs({u: 0 for u in d.values()})) % 289 for w in d.values()}.items()})
print("    f''(1)/2 at indicator:", c0(f2), "-> /17 mod 17 =", (c0(f2) // 17) % 17 if c0(f2) % 17 == 0 else "not div", "; linear d-coefficients mod 17:", lin(f2))
f0 = f.subs({w: 0 for w in d.values()})
tail = sp.expand(sum(sp.diff(f0, x, j).subs(x, 1) / sp.factorial(j) * e ** (j - 1) for j in range(3, 21)))
print("    tail - e^2 (1+e)^17 mod 17 is zero:", sp.Poly(sp.expand(tail - e**2 * (1 + e) ** 17), e, modulus=P).is_zero)
# (b)
I = [12, 13, 14, 16]
V, wt, E = G17.Epoly(J, I, lambda k: 1 if k in I else 2, 3)
W = lambda mm: sum(ee * w for ee, w in zip(mm, wt))
for w in (1, 2, 3):
    terms = {mm: c for mm, c in E.items() if W(mm) == w and c % P}
    print(f"(b) weight {w} terms with coefficient != 0 mod 17:", {" ".join(f"{'d' if V[j] in I else 'y'}{V[j]}^{ee}" for j, ee in enumerate(mm) if ee): c % P for mm, c in terms.items()})
print("    weight 1 exact integer coefficients:", {f"d{V[j]}": E.get(tuple(1 if t == j else 0 for t in range(len(V))), 0) for j in range(len(V)) if V[j] in I})
print("    coefficient of e in E/17: -25 - 6*14*sigma, sigma = +1, -1:", (-25 - 84) % P, (-25 + 84) % P)
# (a') the e^2 coefficient f'''(1)/6 must not depend linearly on the displacements mod 17 (else e^2/17 moves at valuation 1/2)
f3 = sp.expand(sp.diff(f, x, 3).subs(x, 1) / 6)
print("(a') f'''(1)/6 at indicator mod 17:", c0(f3) % P, "; linear d-coefficients mod 17:", lin(f3))
# (a'') unit coefficients b12..b16 used by the low solve: linear displacement dependence mod 17 must vanish
for k in (12, 13, 14, 16):
    print(f"(a'') b{k} at indicator mod 17: {c0(b[k]) % P}; linear d-coefficients mod 17: {lin(b[k])}")
