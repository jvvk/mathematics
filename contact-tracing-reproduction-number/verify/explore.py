"""Numerics for the test-and-trace model: paper formulas, corrected formula, closed form, growth-phase R."""
import warnings
import numpy as np
from scipy.optimize import brentq
from scipy.integrate import quad, IntegrationWarning
warnings.simplefilter("ignore", IntegrationWarning)  # accuracy is checked by the Euler-Lotka column and by scan.py

def u_prob(be, ga, de, p):
    b = be*p; B = ga+de-b
    return de/(ga+de) if b == 0 else (-B+np.sqrt(B*B+4*b*de))/(2*b)

def ENc(be, ga, de, p, K=6000):
    """E[N_C] from the paper's (5)-(6), via the walk's law computed step by step (no closed form used)."""
    b = be*p; up = b/(b+ga); surv = (b+ga)/(b+ga+de)
    M = 1200; x = np.zeros(M+2); x[1] = 1.; tot = 0.; f = 1.
    for k in range(K):
        s = x[1:].sum()*f; tot += s
        if s < 1e-14: break
        y = np.zeros_like(x); y[2:] += up*x[1:-1]; y[0:-1][0:] += (1-up)*np.r_[x[1:]]; y[0] = 0; x = y; f *= surv
    return tot

def R_corr(be, ga, de, p):
    b = be*p; N = ENc(be, ga, de, p); mu = 1+b/(b+ga+de)*N; Rc = N*be*(1-p)/(b+ga+de)
    return (mu-1+Rc)/mu
def R_print(be, ga, de, p):
    b = be*p; N = ENc(be, ga, de, p); mu = 1+b/(b+ga)*N; Rc = N*be*(1-p)/(b+ga+de)
    return (mu-1+Rc)/mu
def R_closed(be, ga, de, p): return be/(ga+de+be*p*u_prob(be, ga, de, p))

def growth(be, ga, de, p):
    """alpha and R_prop (mean total offspring of a typical newborn in the stable growth phase), 0<p<1."""
    b = be*p; u = u_prob(be, ga, de, p); q = 1-u; s2 = ga/(b*q); D = b*(s2-q); c = (1-q)/(s2-1)
    def g(t): e = c*np.exp(-D*t); return (q+s2*e)/(1+e)
    def tilt(a, t0): # integral over t of exp(-a t) * (-g'(t+t0)), with the decay combined in one exponent
        c0 = c*np.exp(-D*t0); k = D*(s2-q)*c0; Tm = 45/(D+a)
        return quad(lambda t: k*np.exp(-(D+a)*t)/(1+c0*np.exp(-D*t))**2, 0, Tm, epsabs=0, epsrel=1e-10, limit=300)[0]
    def mg(t): e = c*np.exp(-D*t); return D*(s2-q)*e/(1+e)**2     # -g'
    m = lambda t: mg(t)/de
    F = lambda a: be*(1-p)*tilt(a, 0.)/de-1
    lo = -D+1e-6*D
    al = brentq(F, lo, be+1, xtol=1e-13)
    T = 60/min(D, D+al, ga+de)
    h = lambda a: (1+c)*np.exp(-(b+ga+de+D)*a/2)/(1+c*np.exp(-D*a))
    def ratio(a): # integral over t of exp(-al t) g'(t+a)/g'(a)
        c0 = c*np.exp(-D*a)
        return quad(lambda t: np.exp(-(D+al)*t)*((1+c0)/(1+c0*np.exp(-D*t)))**2, 0, 45/(D+al), epsabs=0, epsrel=1e-10, limit=300)[0]
    def S(a):
        I = ratio(a)
        return h(a)*((1-p)+p*g(a)*I*be*(1-p))
    x, w = np.polynomial.legendre.leggauss(12); L = 40/(ga+de)
    ed = [0., .3/(be+ga+de)]                       # panels doubling in length: resolves both time scales
    while ed[-1] < L: ed.append(2*ed[-1])
    r = 0.; chk = 0.
    for lo_, hi_ in zip(ed, ed[1:]):
        for xi, wi in zip(x, w):
            a = (hi_-lo_)/2*xi+(hi_+lo_)/2; s = S(a)*wi*(hi_-lo_)/2; r += s; chk += s*np.exp(-al*a)
    return al, be*r, be*chk

if __name__ == '__main__':
    for be, ga, de in [(.75, .25, .05), (.75, .25, .25), (3, 1, .1), (3, .1, .1), (3, .05, 1), (1, 1, 1)]:
        print('beta,gamma,delta', be, ga, de)
        for p in [.001, .1, .2, .3, .5, .7, .9, .99]:
            al, rp, ck = growth(be, ga, de, p)
            print(f'  p={p:5.3f} printed={R_print(be,ga,de,p):.5f} corrected={R_corr(be,ga,de,p):.5f} closed={R_closed(be,ga,de,p):.5f} alpha={al:+.4f} Rprop={rp:.5f} EulerLotka={ck:.5f}')
