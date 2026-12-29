"""Independent estimate of p = 24 * int_{a+c+d<1} E(a,c,d) da dc dd (Claude; coordinates and rule differ from
Codex's: stick-breaking a = x, c = (1-x) y, d = (1-x)(1-y) z, tanh-sinh on each axis, vectorised Newton root)."""
import numpy as np, sys

def ts_nodes(h, kmax):
    k = np.arange(-kmax, kmax+1)*h
    x = np.tanh(np.pi/2*np.sinh(k)); w = h*np.pi/2*np.cosh(k)/np.cosh(np.pi/2*np.sinh(k))**2
    keep = (np.abs(x) < 1)
    return (x[keep]+1)/2, w[keep]/2

def E(a, c, d):
    s = lambda z: np.sin(np.pi*z)
    u = a+c; t = 1-u-d
    lC = np.log(s(u)/s(d)); lD = np.log(s(a)*s(u)/(s(t)*s(a+d)))
    L = -(2*lD)/4  # start; solve g(L) = 2 lD + 3L + log(e^L + C) = 0, g' in [3,4]
    for _ in range(60):
        g = 2*lD+3*L+np.logaddexp(L, lC); gp = 3+1/(1+np.exp(lC-L))
        L = L-g/gp
    q = np.exp(L)
    return np.angle(1+q*np.exp(1j*np.pi*t))/np.pi

for h, km in [(0.12, 40), (0.08, 60), (0.06, 80), (0.045, 110)]:
    x, w = ts_nodes(h, km)
    X, Y = np.meshgrid(x, x, indexing='ij'); WX, WY = np.meshgrid(w, w, indexing='ij')
    tot = 0.0
    for z, wz in zip(x, w):
        a = X; c = (1-X)*Y; d = (1-X)*(1-Y)*z
        jac = (1-X)**2*(1-Y)
        with np.errstate(all='ignore'):
            v = E(a, c, d)
        m = np.isfinite(v)
        tot += wz*np.sum((WX*WY*jac*v)[m])
    print(f"h={h} nodes/axis={len(x)}  p ~ {24*tot:.10f}", flush=True)
