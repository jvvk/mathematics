"""Claude cold check of RT1 circular regime, Case A (independent code).
Solve (1) for h, rebuild weights, brute-force all permitted interval sums (bands discretised),
check W = L (eq. 2) and max |S| <= 1 with equality only at the claimed tight sums."""
from mpmath import mp, mpf, sin, cos, atan, sqrt, findroot, quad
mp.dps = 30
def params(k):
    r = 1/k; R = r + k; t = atan(k)
    def eqs(h):
        a = 2*atan(h); sb = (r*cos(a) - sin(a))/2
        from mpmath import asin
        b = asin(sb)
        z = (1 + (k*sb - 1)/cos(b))/R; X = 1 - r*z; y = (k - h)/R
        return z*cos(a) - (X - 2*y)*sin(a), a, b
    h = findroot(lambda h: eqs(h)[0], mpf('0.1'))
    _, a, b = eqs(h)
    return dict(k=k, r=r, R=R, t=t, h=h, a=a, b=b)
def caseA(P, N=400):
    k, r, R, t, a, b = (P[n] for n in 'k r R t a b'.split())
    q = 2*sin(a)/R
    p = cos(b) - (2*(sin(b) - sin(a)) + (k - r)*(cos(a) - cos(b)))/R - q
    D0 = R*(p - q); g = (b - a)/R
    L = cos(b) - (2*(sin(b)-sin(a)) + (k-r)*(cos(a)-cos(b)))/R + 2*(b-a)/R
    W = p + q + 2*g
    us = [a + (b - a)*(i + mpf(1)/2)/N for i in range(N)]; du = (b - a)/N/R
    band = lambda f, rev: [(f(u)[0]*du, f(u)[1]*du) for u in (reversed(us) if rev else us)]
    # left list in increasing angle: band1 angle t-u (u from b down to a), atom (p,rp), band2 angle pi/2+t-u, atom (q,-kq), band3 angle pi-u, down (0,-Rq)
    left = (band(lambda u: (cos(u)-r*sin(u), r*cos(u)+sin(u)), True) + [(p, r*p)] +
            band(lambda u: (cos(u)+k*sin(u), sin(u)-k*cos(u)), True) + [(q, -k*q)] +
            band(lambda u: (R*sin(u), -R*cos(u)), True) + [(0, -R*q)])
    right = (band(lambda u: (R*sin(u), R*cos(u)), False) + [(p, k*p)] +
             band(lambda u: (cos(u)+k*sin(u), k*cos(u)-sin(u)), False) + [(q, -r*q)] +
             band(lambda u: (cos(u)-r*sin(u), -r*cos(u)-sin(u)), False) + [(0, -D0)])
    def maxnorm(vs, require_all_with_down):
        n = len(vs); best = mpf(0); arg = None
        px = [mpf(0)]; py = [mpf(0)]
        for v in vs: px.append(px[-1] + v[0]); py.append(py[-1] + v[1])
        for i in range(n):
            for j in range(i + 1, n + 1):
                if require_all_with_down and j == n and i != 0: continue   # with down => all (t-b early)
                s2 = (px[j]-px[i])**2 + (py[j]-py[i])**2
                if s2 > best: best, arg = s2, (i, j)
        return sqrt(best), arg, n
    return dict(p=p, q=q, D0=D0, g=g, L=L, W=W, left=maxnorm(left, True), right=maxnorm(right, False))
if __name__ == '__main__':
    import sys
    for kk in (sys.argv[2].split(',') if len(sys.argv) > 2 else ['0.70', '0.72', '0.75', '0.78', '0.784']):
        P = params(mpf(kk)); C = caseA(P, N=int(sys.argv[1]) if len(sys.argv) > 1 else 120)
        print(kk, 'a,b(deg)=%.6f %.6f' % (float(P['a']*180/mp.pi), float(P['b']*180/mp.pi)),
              'W-L=%.2e' % float(C['W']-C['L']), 'L=%.12f' % float(C['L']),
              'p>q>0', bool(C['p'] > C['q'] > 0),
              'maxL=%.15f' % float(C['left'][0]), C['left'][1:], 'maxR=%.15f' % float(C['right'][0]), C['right'][1:])
