"""Claude: the seven skipped small-f intervals of RT3 high.md (0 <= f <= .02), symbolically and with Arb.
Need |S|^2 <= M^2 (1 + a^2) with M = p + W sqrt(1+f^2) >= 1, so |S|^2 <= 1 + a^2 suffices."""
from boxes import ball
import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, ctx
from mpmath import mpf
ctx.prec = 120
k, f = sp.symbols('k f', positive=True)
r = 1/k; R = r + k; a = k/3; p0 = 4*k/(3*R); w0 = p0/2
p = p0 - f; w = w0 - sp.Rational(11, 20)*f; W = 1 - p; z = W - w; T = 2*a + sp.Rational(11, 10)*f
A = (R*f, R); B = (1 + k*f, f - k); C = (1 - r*f, -r - f)
L = [(w*A[0], w*A[1]), (z*A[0], z*A[1]), (p, p*k), (W*C[0], W*C[1]), (0, -T)]
Rr = [(p, p*r), (W*B[0], W*B[1]), (0, T - R*p)]
S = lambda lst, i, j: (sum(v[0] for v in lst[i:j+1]), sum(v[1] for v in lst[i:j+1]))
n2 = lambda v: sp.expand(v[0]**2 + v[1]**2)
out = {}
# left 0-4 vs right 0-2: same norm
out['L04 = R02 norm'] = sp.simplify(n2(S(L, 0, 4)) - n2(S(Rr, 0, 2))) == 0
fams = {'R02': S(Rr, 0, 2), 'L13': S(L, 1, 3), 'L14': S(L, 1, 4), 'R01': S(Rr, 0, 1), 'R12': S(Rr, 1, 2)}
quot = {}
for nm, v in fams.items():
    d = sp.together(n2(v) - (1 + a**2))
    at0 = sp.simplify(d.subs(f, 0))
    out[nm + ' tight at f=0'] = at0 == 0
    quot[nm] = sp.lambdify((k, f), sp.cancel(sp.together(d/f)), modules=[{'sqrt': lambda x: x.sqrt()}])
v23 = S(L, 2, 3)
fx, fy = sp.lambdify((k, f), v23[0], modules=[{'sqrt': lambda x: x.sqrt()}]), sp.lambdify((k, f), v23[1], modules=[{'sqrt': lambda x: x.sqrt()}])
fa = sp.lambdify((k,), a, modules=[{'sqrt': lambda x: x.sqrt()}])
assert sp.simplify((v23[1] - a).subs(f, 0) - (k - r)) == 0      # y - a = (k - 1/k) + f g at f = 0
fg = sp.lambdify((k, f), sp.cancel(sp.together((v23[1] - a - (k - r))/f)), modules=[{'sqrt': lambda x: x.sqrt()}])
assert sp.simplify(v23[0] - (1 - r*f*W)) == 0                    # x = 1 - r f W <= 1 since W >= 0
def okbox(k0, k1, f0, f1):
    kb = ball(k0, k1); fb = ball(f0, f1)
    if not all(q(kb, fb) < 0 for q in quot.values()): return False
    x, y = fx(kb, fb), fy(kb, fb)
    return bool(x >= 0 and fg(kb, fb) < 0 and y >= -fa(kb))   # x <= 1 since W = 1 - p0 + f >= 0 (checked below)

def adapt(k0, k1, f0, f1, d=0):
    if okbox(k0, k1, f0, f1): return 1, 0
    if d >= 8: return 0, 1
    km, fm = (k0+k1)/2, (f0+f1)/2; n = b = 0
    for kk in ((k0, km), (km, k1)):
        for ff in ((f0, fm), (fm, f1)):
            x, y = adapt(kk[0], kk[1], ff[0], ff[1], d+1); n += x; b += y
    return n, b
nb = bad = 0
for i in range(20):
    for j in range(4):
        x, y = adapt(mpf('0.9695') + (1 - mpf('0.9695'))*i/20, mpf('0.9695') + (1 - mpf('0.9695'))*(i+1)/20, mpf('0.005')*j, mpf('0.005')*(j+1))
        nb += x; bad += y
kk = arb('0.98475', '0.01525'); out['W>=0 (p0 <= 1)'] = bool(4*kk/(3*(1/kk + kk)) <= 1)
out['boxes'] = nb; out['failures'] = bad
print(out)
import json as _j; _j.dump(out, open('rt3_high_small_hand.json', 'w'), indent=1, default=str)
if bad: raise SystemExit(1)
# diagnose
kb = arb('0.98'); 
for fv in ('0.0001', '0.01', '0.02'):
    fb = arb(fv); print(fv, {nm: float(q(kb, fb).mid()) for nm, q in quot.items()}, 'x', float(fx(kb, fb).mid()), 'y', float(fy(kb, fb).mid()), 'a', float(fa(kb).mid()))
