"""Claude: certify RT1 escape inequalities (4) over [0.70, k*] (circular) and [k*, 1] (straight) with Arb,
and check the tight identities of (3) on a grid."""
from boxes import ball
import math
from flint import arb, ctx
from mpmath import mpf
import rt1_rigorous as m
ctx.prec = 160
KS_LO, KS_HI = mpf('0.78497785869'), mpf('0.78497785870')
def ball(k0, k1): return ball(k0, k1)
def ineq4(k, X, y, z):
    t = k.atan(); s = k/(1+k*k).sqrt(); c = 1/(1+k*k).sqrt(); R = 1/k + k
    d = (z/y).atan(); mB = (y*y + z*z).sqrt()
    return [bool(d > 0), bool(t - d > 0), bool(X - c > 0), bool((X-y)*R*(t+d).sin() - 1 > 0), bool((X-y)*d.cos() + mB - s > 0)]
def circ_box(k0, k1):
    k = ball(k0, k1)
    hm0, hm1 = m.hroot_float(k0), m.hroot_float(k1)
    for pad in ('1e-9', '1e-8', '1e-7', '1e-6', '1e-5'):
        h_lo, h_hi = mpf(min(hm0, hm1)) - mpf(pad), mpf(max(hm0, hm1)) + mpf(pad)
        if m.F_of(k, arb(str(h_lo)))[0] > 0 and m.F_of(k, arb(str(h_hi)))[0] < 0: break
    else: return False
    _, P = m.F_of(k, ball(h_lo, h_hi))
    return all(ineq4(k, P['X'], P['y'], P['z']))
def str_box(k0, k1):
    k = ball(k0, k1); r = 1/k; l = r/3; y = 1/(3*(1+l*l)); z = l*y; X = 3*y
    return all(ineq4(k, X, y, z))
def split(f, k0, k1, d=0):
    if f(k0, k1): return True
    if d > 12: return False
    mid = (k0+k1)/2
    return split(f, k0, mid, d+1) and split(f, mid, k1, d+1)
w = mpf('0.001'); bad = []
k = mpf('0.70'); n = 0
while k < KS_HI:
    k1 = min(k + w, KS_HI)
    if not split(circ_box, k, k1): bad.append(('circ', str(k)))
    k = k1; n += 1
k = KS_LO
while k < 1:
    k1 = min(k + w, mpf(1))
    if not split(str_box, k, k1): bad.append(('str', str(k)))
    k = k1; n += 1
print('ineq (4):', n, 'boxes, failures', bad)
# tight identities of (3), circular case: first bound = 1 at u=0 and u=a; second = 1 at u=b
worst = 0
for i in range(0, 85):
    kk = 0.70 + i*0.001
    if kk >= 0.78497785869: break
    from mpmath import mp, findroot
    h = m.hroot_float(kk); r = 1/kk; R = r+kk; a = 2*math.atan(h); sb = (r*math.cos(a)-math.sin(a))/2; b = math.asin(sb)
    z = (1+(kk*sb-1)/math.cos(b))/R; X = 1-r*z; y = (kk-h)/R
    f1 = lambda u: math.cos(u) + (kk - R*y)*math.sin(u); f2 = lambda u: (X - kk*z)*math.cos(u) + kk*math.sin(u)
    worst = max(worst, abs(f1(0)-1), abs(f1(a)-1), abs(f2(b)-1), abs(X+r*z-1), abs(kk*X+z-kk))
print('identities (3) worst deviation on grid:', worst)
