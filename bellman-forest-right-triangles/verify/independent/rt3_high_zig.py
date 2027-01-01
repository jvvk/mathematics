"""Claude: escape of the RT3 high zigzag (0,0),(1,-a),(2,0),(3,-a), a = k/3, scaled by 1/(3+ka), on [.9695, 1].
Hull = parallelogram with generators g1 = (2,0), g2 = (1,h), h = -a (paper) or +a (mirror image = other handedness).
G(u) = max_i |n_i(u).g1| + max_i |n_i(u).g2| (three normals sum to zero); between projection zeros G is a positive
sinusoid, so min G is attained at a projection zero. Certify G >= 3 + ka at every zero (Arb, k-boxes); report
which are tight."""
from boxes import ball
import sys
from flint import arb, ctx
from mpmath import mpf
ctx.prec = 160
PI = arb.pi()
def rot(v, u): cu, su = u.cos(), u.sin(); return (v[0]*cu + v[1]*su, -v[0]*su + v[1]*cu)
def G(k, h, u):
    r = 1/k; R = r + k; N = [(arb(1), k), (arb(-1), r), (arb(0), -R)]
    tot = arb(0)
    for g in ((arb(2), arb(0)), (arb(1), h)):
        vals = [rot(n, u) for n in N]; vals = [(v[0]*g[0] + v[1]*g[1]).abs_upper() for v in vals]
        tot += max(arb(x) for x in vals) if False else arb(max(vals))
    return tot
def Glo(k, h, u):   # rigorous lower bound: max of lower bounds of |.|
    r = 1/k; R = r + k; N = [(arb(1), k), (arb(-1), r), (arb(0), -R)]
    tot = arb(0)
    for g in ((arb(2), arb(0)), (arb(1), h)):
        lows = []
        for n in N:
            v = rot(n, u); x = v[0]*g[0] + v[1]*g[1]
            lows.append(x if x > 0 else (-x if x < 0 else arb(0)))
        best = lows[0]
        for x in lows[1:]:
            if x.lower() > best.lower(): best = x
        tot += best
    return tot
def zeros(k, h):
    r = 1/k; R = r + k; N = [(arb(1), k), (arb(-1), r), (arb(0), -R)]
    out = []
    for g in ((arb(2), arb(0)), (arb(1), h)):
        for n in N:
            num = n[0]*g[0] + n[1]*g[1]; den = n[1]*g[0] - n[0]*g[1]   # cos u * num + sin u * den = 0
            u0 = (-num/den).atan()
            out += [u0, u0 + PI]
    return out
def box(k0, k1):
    kb = ball(k0, k1); res = []
    for sgn in (-1, 1):
        h = sgn*kb/3
        for u in zeros(kb, h):
            v = Glo(kb, h, u) - (3 + kb*kb/3)
            res.append(v)
    return res
if __name__ == '__main__':
    km = arb('0.98'); 
    for sgn in (-1, 1):
        h = sgn*km/3
        print('h sign', sgn, ['%.6f' % float((Glo(km, h, u) - (3 + km*km/3)).mid()) for u in zeros(km, h)])
def sweep(n=310):
    bad = 0
    for i in range(n):
        k0 = mpf('0.9695') + (mpf(1) - mpf('0.9695'))*i/n; k1 = mpf('0.9695') + (mpf(1) - mpf('0.9695'))*(i+1)/n
        res = box(k0, k1)
        for j, v in enumerate(res):
            if j % 12 in (4, 5): continue          # u = 0, pi: exact by hand (G = 3 + k^2/3, resp. 10/3 >= 3 + k^2/3)
            if not (v > 0): bad += 1
    return n, bad
if __name__ == '__main__' and len(sys.argv) > 1:
    print('boxes, failures:', sweep())
