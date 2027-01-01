"""Brute-force (non-rigorous) test of RT2's ordinary sharp weights: max permitted |S| * L / W should be 1 + O(N^-2)."""
import math, sys
from flint import arb, ctx
import engine as E, rt2_direct as m
ctx.prec = 120
def run(kf, N):
    h = m.hroot(kf); km = arb(repr(kf)); F, L, P = m.sys1(km, arb(repr(h)))
    a, b, w = P['a'], P['b'], P['w']; t = km.atan(); r = 1/km; R = r + km
    d = b - 2*w; sa, ca, sb, cb = a.sin(), a.cos(), b.sin(), b.cos()
    Qy = 2*t.cos()*w.sin(); q = (2*sa - Qy)/R
    pq = ca - 2*(sb - sa + km*(ca - cb))/R; p = pq - q
    atoms = [(lambda k: arb(0), lambda k, v=p: v), (lambda k: E.PI, lambda k, v=q: v),
             (lambda k: k.atan(), lambda k, v=2*w.sin()/R: v), (lambda k: E.PI + k.atan(), lambda k, v=2*w.sin()/R: v)]
    if float(d.mid()) > float(a.mid()):
        for i in range(N):
            x = a + (d - a)*(2*i + 1)/(2*N); dm = (d - a)/N/R
            atoms.append((lambda k, x=x: x, lambda k, v=dm: v))
            atoms.append((lambda k, x=x: E.PI + x, lambda k, v=dm: v))
    left, right, W, st = E.build_lists(km, km, atoms, 2*sa)
    if left is None: return st
    condL = {'early_from': t - d}
    condR = {'late_upto': t} if kf <= 0.615 else ({'late_upto': 3*t/4} if kf <= 0.652 else {})
    best = 0; arg = None
    for side, lst, cond in (('L', left, condL), ('R', right, condR)):
        n = len(lst)
        for i in range(n):
            sx = sy = arb(0)
            for j in range(i + 1, n + 1):
                sx += lst[j-1][3][0]; sy += lst[j-1][3][1]
                if not E.permitted(lst, i, j, cond.get('early_from'), cond.get('late_upto')): continue
                val = float(((sx*sx + sy*sy).sqrt()*L/W).mid())
                if val > best: best, arg = val, (side, i, j, n)
    return best, arg, float((W - L).mid())
for kf in [0.578, 0.6, 0.615, 0.63, 0.652, 0.66, 0.68, 0.699]:
    print(kf, 'N=40', run(kf, 40), 'N=80 max', run(kf, 80)[0], flush=True)
