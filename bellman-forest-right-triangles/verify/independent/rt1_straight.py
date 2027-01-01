"""Claude cold check of RT1 straight-regime table (independent of Codex table.py).
Vectors (6) derived by hand from P=(1,k), Q=(-1,r), N=(0,-R) at u=0, pi; outward coords."""
import sympy as sp
x = sp.symbols('x', positive=True)          # x = r^2
r = sp.sqrt(x); k = 1/r; R = r + k
T = 2*r/3; M2 = 1 + x/9
def lists(p, q):
    left = [(p, r*p), (q, -k*q), (0, -T)]
    right = [(p, k*p), (q, -r*q), (0, T - R*p)]
    return left, right
def s(vs, idx):
    return (sum(vs[i-1][0] for i in idx), sum(vs[i-1][1] for i in idx))
cases = {'I': 2*r/(3*R), 'II': (k - r/3)/R}
allowed_left = {'I': ['1', '2', '12', '123'], 'II': ['2', '3', '23', '123']}
ok = True
for c, q in cases.items():
    p = 1 - q
    L, Rt = lists(p, q)
    for side, vs, idxs in (('+', L, allowed_left[c]), ('-', Rt, ['1', '2', '3', '12', '23', '123'])):
        for idx in idxs:
            a, b = s(vs, [int(ch) for ch in idx])
            d = sp.factor(sp.simplify(M2 - a**2 - b**2))
            # nonnegative on 1 <= x <= 3 ?  check by sampling dense rationals + sympy solve of sign changes
            roots = [rt for rt in sp.solve(sp.numer(sp.together(d)), x) if rt.is_real and 1 < rt < 3] if d != 0 else []
            vals = [d.subs(x, sp.Rational(n, 100)) for n in range(100, 301, 5)]
            good = all(v >= 0 for v in vals) and not roots
            ok &= good
            print(c, side + idx, d, 'OK' if good else 'FAIL')
    print(c, 'q in [0,1]:', [sp.N(q.subs(x, v)) for v in (1, 2, 3)])
print('ALL OK' if ok else 'SOME FAIL')
