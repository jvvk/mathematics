"""Small-degree Gaussian counts and sampling in stable polynomial coordinates."""
from math import log, pi, lgamma
import numpy as np

rng = np.random.default_rng(20261225)
N = 200000
print('Half-normal coefficient trials per degree:', N)
print('n     stable    p_est          q_est')
for n in range(1, 9):
    a = np.abs(rng.standard_normal((N,n+1)))
    # Real Schur reduction, ascending powers. For Hurwitz use (1+w)^j (w-1)^(n-j).
    def count(b):
        for _ in range(n):
            b = b[np.abs(b[:,0]) < np.abs(b[:,-1])]
            b = b[:,1:]*b[:, -1:] - b[:,0:1]*b[:, -2::-1]
            b /= b[:,-1:]
        return len(b)
    mat = np.array([np.polynomial.polynomial.polymul(
        np.polynomial.polynomial.polypow([1,1], j),
        np.polynomial.polynomial.polypow([-1,1], n-j)) for j in range(n+1)])
    hits = count(a @ mat)
    print(f'{n:2d} {hits:9d} {hits/N/2**n:12.7g} {count(a*rng.choice([-1,1], a.shape))/N:12.7g}')

# Uniform volume in the coefficient slice P(1)=1 of stable polynomials.
# t chosen so even coefficients are weighted by 1+t.
M = 30000
print('Slice samples:', M)
print('n        p_est       log(p)/n^2     scaled_p   rel_SE')
a = np.ones((M,1))
logvol = 0
for n in range(1, 101):
    v,u = (n-1)//2+1, n//2+1
    t = 2*rng.beta(u,v,(M,1))-1
    a = (np.pad(a, ((0,0),(1,0))) + np.pad(a,((0,0),(0,1)))) * (1+t*(-1.)**np.arange(n+1))/2
    logvol += lgamma(u)+lgamma(v)-lgamma(u+v)
    if n <= 10 or n in [20,40,60,80,100]:
        w = np.linalg.norm(a,axis=1)**(-n-1)
        lp = lgamma((n+1)/2)-(n+1)/2*log(pi)+logvol+log(w.mean())
        scaled = np.exp(lp+n*(n+1)*log(2)/2-n*log(pi*n)/4)
        value = f"{np.exp(lp):12.6g}" if lp > -700 else f"10^{lp/log(10):9.3f}"
        print(f'{n:3d} {value} {lp/n**2:12.8f} {scaled:12.8f} {w.std(ddof=1)/w.mean()/np.sqrt(M):8.5f}')

# Independent check via the variance correction, truncating W at 1000.
rng = np.random.default_rng(271828)
M = 60000
W = np.zeros(M)
prior, last = 0., 1.
log_D = 0.
print('Variance correction samples:', M)
print('n    n^0.25 D_n     mean(exp(W_n))   C_approx   MC_SE')
for n in range(1, 1001):
    m = n//2
    t = 2*rng.beta(m+1,(n+1)//2,M)-1
    W += 0.5*prior*t*(1-last**2) - 0.25*(last*t)**2
    prior,last = last,t
    if n%2:
        log_D += 2*lgamma(m+1)-lgamma(m+0.5)-lgamma(m+1.5)
    if n in (10,100,1000):
        d = n**0.25*np.exp(log_D)
        c = d*pi**0.25*np.exp(W+1/16)/np.sqrt(2)
        print(f'{n:4d}  {d:12.8f}  {np.exp(W).mean():14.8f}  {c.mean():10.7f} {c.std(ddof=1)/np.sqrt(M):8.6f}')
