"""Floating-point cross-check only. The proof uses neither sampling nor SciPy."""
import numpy as np
from scipy.optimize import brentq
pi = np.pi
sin,cos = np.sin,np.cos
def unit(t):
    return np.exp(1j*t)
def check(alpha):
    b = (pi-alpha)/2
    C,S = cos(b),sin(b)
    def data(s):
        z = 2*S*s
        q = np.sqrt((1-z)/(1+z))
        return C+q*S, .5/np.sqrt(1-s*s), q
    def diff(s):
        X,d,q = data(s)
        return X-d
    s = .5 if diff(.5)>=0 else brentq(diff,0,.5,xtol=1.e-15)
    X,d,q = data(s)
    a,c = b-np.arccos(2*S*s), np.arcsin(s)
    k = cos(a)/S
    arc = -d+unit(np.linspace(c,a,401))
    right = np.r_[d,arc,arc[-1]+q*1j*unit(a)]
    path = np.r_[right,-right[::-1].conj()]
    length = np.abs(np.diff(path)).sum()
    exact = 2*(a-c+k)
    assert abs(exact-length)<1.0e-8
    test = np.linspace(-b,b,1501)
    widths = np.ptp((unit(-test)[:,None]*path).real,axis=1)
    assert min(widths)>1-6.e-8
    t = np.linspace(-pi,pi,1501)
    for B in [b,(b+pi/2)*.5,pi/2]:
        kernel = np.zeros_like(t)
        for sign in [1,-1]:
            kernel += k*np.maximum(0,cos(t-sign*B))
            # Integrate positive projections with a midpoint rule.
            m = c+(a-c)*(np.arange(400)+.5)/400
            kernel += (a-c)*np.maximum(0,cos(t[:,None]-sign*m)).mean(axis=1)
        assert max(kernel)<1+2.e-7
    return exact*sin(alpha),2*max(X-d,0)*sin(alpha)
if __name__=='__main__':
    print('angle   length       central segment')
    for j in range(45,61):
        length,bar = check(np.radians(j))
        print(f'{j}      {length:.9f}  {bar:.9f}')
