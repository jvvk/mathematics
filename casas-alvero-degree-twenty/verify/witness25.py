"""Check the introduction's example F: for every k = 1..19 some y in {0, 1} has F^(k)(y) = 0 exactly and F(y) = 0 mod 25."""
import sympy as sp
x = sp.symbols("x")
F = x**20 - 20*x**19 + 2280*x**17 - 24225*x**16 + 151315164*x**10
assert F.subs(x, 1) % 25 == 0 and F.subs(x, 1) != 0
print("F(1) =", F.subs(x, 1), "=", sp.factorint(F.subs(x, 1)))
for k in range(1, 20):
    d = sp.diff(F, x, k)
    w = [y for y in (0, 1) if d.subs(x, y) == 0]
    assert w, k
    print(k, w)
print("roots of F: 0 with multiplicity", min(i for i, c in enumerate(sp.Poly(F, x).all_coeffs()[::-1]) if c))
print("PASS")
