"""Claude: RT3 slope.md upper branch [.52026166, .5203] (= the RT2 asymmetric system, d = 0) and the transition
window [.52026164, .52026166].
Upper: rt2_asym_lower / rt2_asym_escape certificates, except the left omit-first bound, whose squared norm minus 1 is
p (p - 2 s sin(t+lam)) / s^2 (hand identity), i.e. needs u = p - 2s sin(t+lam) <= 0: from u' < 0 (interval implicit
derivative) on [.52026, .5203] and u < 0 at .52026166.
First branch: d' < 0 on [.52025, .52027] and d > 0 at .52026164.
Window: both certificates without their sign tests; zeros of d and u coincide (by hand: at u = 0 the upper solution
solves the first system with d = 0; it lies in the first system's Krawczyk uniqueness box)."""
import json
import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, arb_mat, ctx
from mpmath import mpf, mp
import rt2_asym as AS, rt2_asym_lower as AL, rt2_asym_escape as AE
import rt3_slope_first as SF, rt3_slope_lower as SL, rt3_slope_escape as SE
ctx.prec = 160
out = {}
# implicit derivatives
fFk_up = sp.lambdify((AS.kS,) + AS.Z, [sp.diff(f_, AS.kS) for f_ in AS.F], modules=[{'sqrt': lambda v: arb(v).sqrt() if not isinstance(v, arb) else v.sqrt()}])
def u_and_du(k0, k1):
    kb, K = AS.krawczyk(k0, k1)
    if K is None: return None, None
    J = arb_mat([[AS.fJ(kb, *K)[i, j] for j in range(10)] for i in range(10)])
    Fk = arb_mat([[v if isinstance(v, arb) else arb(v)] for v in fFk_up(kb, *K)])
    dz = J.solve(-Fk)
    G, l, A, B, p, h, D, m, n, y = K; dG, dl, dA, dB, dp = (dz[i, 0] for i in range(5))
    t = kb.atan(); s = t.sin(); c = t.cos(); L = (1 - l*l).sqrt()
    u = p - 2*s*(s*L + c*l)
    ds = c**3; dc = -s*c**2          # d/dk of sin t, cos t with t = atan k: dt/dk = c^2
    dL = -l*dl/L
    du = dp - 2*(ds*(s*L + c*l) + s*(ds*L + s*dL + dc*l + c*dl))
    return u, du
def d_and_dd(k0, k1):
    kb, K = SF.krawczyk(k0, k1)
    if K is None: return None, None
    J = arb_mat([[SF.A_(v) for v in row] for row in SF.fJl(kb, *K)])
    Fk = arb_mat([[SF.A_(v)] for v in SF.fFk(kb, *K)])
    dz = J.solve(-Fk)
    return K[10], dz[10, 0]
def sweep(fn, a, b, w):
    n, bad, k = 0, [], a
    while k < b:
        k1 = min(k + w, b); x, dx = fn(k, k1); n += 1
        if dx is None or not (dx < 0): bad.append(float(k))
        k = k1
    return n, bad
kt0, kt1 = mpf('0.52026164'), mpf('0.52026166')
out["u'<0 on [.52026,.5203]"] = sweep(u_and_du, mpf('0.52026'), mpf('0.5203'), mpf('0.000002'))
out["d'<0 on [.52025,.52027]"] = sweep(d_and_dd, mpf('0.52025'), mpf('0.52027'), mpf('0.000002'))
u1, _ = u_and_du(kt1, kt1 + mpf('1e-30')); d0, _ = d_and_dd(kt0, kt0 + mpf('1e-30'))
u0, _ = u_and_du(kt0, kt0 + mpf('1e-30')); d1, _ = d_and_dd(kt1, kt1 + mpf('1e-30'))
out['signs: u(kt1)<0, d(kt0)>0, u(kt0)>0, d(kt1)<0'] = [bool(u1 < 0), bool(d0 > 0), bool(u0 > 0), bool(d1 < 0)]
print(out, flush=True)
# upper-branch certificates
def upper_lower(k0, k1):
    r = AL.check_box(k0, k1)
    return 'ok' if r in ('ok', 'hand (G+A)^2+(Y-g)^2<1') else r
def adapt(fn, a, b, w, maxd=10):
    n, bad, k = 0, [], a
    while k < b:
        k1 = min(k + w, b); st = [(k, k1, 0)]
        while st:
            x0, x1, dd = st.pop(); r = fn(x0, x1)
            if r == 'ok': n += 1
            elif dd < maxd: st += [(x0, (x0+x1)/2, dd+1), ((x0+x1)/2, x1, dd+1)]
            else: bad.append((float(x0), float(x1), r))
        k = k1
    return n, bad
out['upper lower'] = adapt(upper_lower, kt1, mpf('0.5203'), mpf('0.00001')); print('upper lower', out['upper lower'], flush=True)
out['upper escape'] = adapt(AE.check_box, kt1, mpf('0.5203'), mpf('0.00001')); print('upper escape', out['upper escape'], flush=True)
# window: upper certificate (u-test already dropped) and first-branch certificate without d > 0
out['window upper lower'] = adapt(upper_lower, kt0, kt1, kt1 - kt0)
out['window upper escape'] = adapt(AE.check_box, kt0, kt1, kt1 - kt0)
SL.SIGN_D = False
out['window first lower'] = adapt(SL.check_box, kt0, kt1, kt1 - kt0)
out['window first escape'] = adapt(SE.check_box, kt0, kt1, kt1 - kt0)
# upper solution inside the first system's uniqueness box on the window
kb, Kf = SF.krawczyk(kt0, kt1); z0a, rr = SF.LAST_BOX
kbu, Ku = AS.krawczyk(kt0, kt1); G, l, A, B, p, h, D, m, n, y = Ku
L = (1 - l*l).sqrt(); a = (1 - A*A).sqrt(); b = (1 - B*B).sqrt(); g = (1 - G*G).sqrt()
upper_as_first = [L, l, A, a, B, b, G, g, p, n, arb(0), y, m]
inside = all(((v - z0a[i]).abs_upper() < rr) for i, v in enumerate(upper_as_first))
out['upper solution (with d=0) inside first Krawczyk box on window'] = bool(inside)
print(out)
json.dump(out, open('rt3_slope_upper.json', 'w'), indent=1, default=str)
