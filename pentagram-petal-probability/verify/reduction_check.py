"""Claude's cold check of Codex's pentagram reduction (no shared code with route-r1).
1. For fixed (a,c,d), the Lebesgue measure of {e in (0,t): A0^2 < A1 A2} (Cartesian petal areas, brute grid)
   equals E = arg(1 + q* e^{i pi t})/pi, q* the root of D^2 q^3 (q + C) = 1.
2. Monte Carlo of p using E (integrating e out exactly) agrees with direct simulation and with 0.4999463."""
import numpy as np, math, cmath, sys
def cr(p, q): return p[0]*q[1]-p[1]*q[0]
from scipy.optimize import brentq

def pts_from_gaps(g):
    th = 2*np.pi*np.concatenate([[0], np.cumsum(g)[:4]])
    return np.stack([np.cos(th), np.sin(th)], -1)

def inter(a, b, c, d):
    v, w = b-a, d-c
    t = cr(c-a, w)/cr(v, w)
    return a + t*v

def petals(P):
    out = []
    for j in range(5):
        a, b, c, d, e = (P[(j+k) % 5] for k in range(5))
        r, s = inter(a, c, b, e), inter(a, d, b, e)
        out.append(abs(cr(r-a, s-a))/2)
    return out

def event(g):
    A = petals(pts_from_gaps(g))
    return A[0]**2 < A[1]*A[2]

s = lambda z: math.sin(math.pi*z)
def E_codex(a, c, d):
    u = a+c; t = 1-u-d
    C = s(u)/s(d); D = s(a)*s(u)/(s(t)*s(a+d))
    lq = brentq(lambda L: 2*math.log(D)+3*L+math.log(math.exp(L)+C), -700, 700); qs = math.exp(lq)
    return cmath.phase(1+qs*cmath.exp(1j*math.pi*t))/math.pi

rng = np.random.default_rng(20261229)
worst = 0
for trial in range(40):
    x = rng.dirichlet([1]*5); a, b, c, d, e = x
    t = b+e; n = 4000
    es = (np.arange(n)+0.5)/n*t
    meas = sum(event(np.array([a, t-ei, c, d, ei])) for ei in es)*t/n
    Ec = E_codex(a, c, d)
    worst = max(worst, abs(meas-Ec))
print(f"1. max |grid measure - E| over 40 slices: {worst:.2e} (grid step ~5e-5)")

# 2. Direct simulation vs E-based Monte Carlo (independent estimators).
N = 100000
direct = np.mean([event(rng.dirichlet([1]*5)) for _ in range(N)])
M = 200000
vals = np.empty(M)
for i in range(M):
    a, b, c, d, e = rng.dirichlet([1]*5)
    vals[i] = E_codex(a, c, d)/(b+e)  # P(event | a,c,d) under uniform e given t
print(f"2. direct sim p = {direct:.4f} (SE {math.sqrt(.25/N):.4f}); conditional MC p = {vals.mean():.5f} (SE {vals.std()/math.sqrt(M):.5f})")
