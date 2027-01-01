"""Claude: certify RT2's escape inequalities on [1/sqrt3, .7] (Arb boxes)."""
from flint import arb, ctx
from mpmath import mpf
import rt2_sharp_rig as S
ctx.prec = 160
def box(k0, k1):
    pr = S.params(k0, k1)
    if pr is None: return 'root'
    km, k, L, P, Pm = pr
    r = 1/k; R = r + k; t = k.atan(); s, c = t.sin(), t.cos()
    a, b, w, z, X, y = (P[n] for n in 'a b w z X y'.split())
    d = b - 2*w; j = (w/2).tan()
    f = (k - d.sin() - j*d.cos())/(R*b.cos())
    sq2 = arb(2).sqrt()
    conds = {
        'X>2y': X - 2*y > 0, '0<a': a > 0, 'a<t': t - a > 0, 'a<=d': not bool(d - a < 0), 'd<=t': not bool(d - t > 0),
        'b<pi/2-t': arb.pi()/2 - t - b > 0, 'f>0': f > 0,
        't+pi/4 (F)': ((X - z)/c + (X - y)/s + R*f*(b.sin()*(c - s) - b.cos()*(s + c)))/sq2 - 1 > 0,
        't+pi/4 (A)': ((X - z)/c + (X - y)/s)/sq2 - 1 > 0,
        '(X-z)(1+r)/(c sqrt2)>1': (X - z)*(1 + r)/(c*sq2) - 1 > 0,
        'X/s+z/c>1': X/s + z/c - 1 > 0, 'X/s>1': X/s - 1 > 0, 'X/c>=1 (w=0 only)': (not bool(X/c - 1 < 0)) if not (w > 0) else True, 'L<1': 1 - L > 0,
    }
    bad = [n for n, v in conds.items() if not v]
    return 'ok' if not bad else ','.join(bad)
def split(k0, k1, d=0):
    r = box(k0, k1)
    if r == 'ok' or d >= 10: return r if r == 'ok' else f'{r} @[{k0},{k1}]'
    mm = (k0+k1)/2; x = split(k0, mm, d+1)
    return x if x != 'ok' else split(mm, k1, d+1)
k = mpf('0.57735'); bad = []; n = 0
while k < mpf('0.7'):
    k1 = min(k + mpf('0.001'), mpf('0.7')); r = split(k, k1)
    if r != 'ok': bad.append(r)
    k = k1; n += 1
print(n, 'boxes; failures', bad[:5])
