"""RT2 with reflections, main construction (both.md formula (1)), Claude's own code."""
import mpmath as mp
mp.mp.dps = 40
def quantities(k, h):
    t = mp.atan(k); s, c = mp.sin(t), mp.cos(t); r = 1/k; R = r + k
    x = (1 - R*h)/2; w = c - 1 + k*h; D = 2*x + w; m2 = (1-r*h)**2 + (s-h)**2 - s**2
    m = mp.sqrt(m2); n = c - R*h
    a = mp.atan2(1 - r*h, s - h) + mp.atan(m/s)
    b = mp.atan2(D + k*h, s - 2*h) - mp.atan(n/s)
    p = mp.mpf(1)/2 - mp.cos(a); A = mp.cos(b) - k*(mp.sin(b) - mp.sin(a))
    F = R*p + r*A + k*(mp.cos(a) - mp.cos(b)) - mp.sin(b)
    return dict(t=t, s=s, c=c, x=x, w=w, D=D, m=m, n=n, a=a, b=b, p=p, A=A, F=F,
                L=2*(x + m + s*(b - a) + n), W=2*(p + c*A + s*(b - a)))
def solve(k):
    k = mp.mpf(k); t = mp.atan(k); c = mp.cos(t); R = 1/k + k
    hs = [c/R*i/2000 for i in range(1, 2000)]
    prev = None
    for h in hs:
        s = mp.sin(t)
        if (1 - h/k)**2 + (s - h)**2 - s**2 <= 0: break
        F = quantities(k, h)['F']
        if prev is not None and prev[1] > 0 > F:
            return mp.findroot(lambda z: quantities(k, z)['F'], (prev[0], h), solver='bisect' if False else 'anderson')
        prev = (h, F)
    raise ValueError('no root')
if __name__ == '__main__':
    for k in ['0.497', '0.53', '0.57735', '0.6', '0.62', '0.627']:
        h = solve(k); q = quantities(mp.mpf(k), h)
        print(k, mp.nstr(h, 12), 'E', mp.nstr(q['L'], 15), 'L-W', mp.nstr(q['L'] - q['W'], 3),
              'a', mp.nstr(q['a'], 6), 'b', mp.nstr(q['b'], 6), '2a+t-pi', mp.nstr(2*q['a'] + q['t'] - mp.pi, 4),
              'cb', mp.nstr(mp.cos(q['b']), 4), 's-ca', mp.nstr(q['s'] - mp.cos(q['a']), 4))
        # identity off the root?
        q2 = quantities(mp.mpf(k), h*mp.mpf('1.01')); print('   off-root L-W', mp.nstr(q2['L'] - q2['W'], 3))
