from experiment import lam
import numpy as np
import mpmath as mp
from scipy.special import gammaln,loggamma,bdtr
from scipy.integrate import simpson
from scipy.optimize import brentq

# Euler transform of alternating Dirichlet series. No certification.
def alt(s,q):
    K=180
    k=np.arange(K)
    w=bdtr(K-k-1,K,0.5)*(-1.)**k
    x=np.log(1+k*(1 if q==1 else 2))
    v=np.exp(-s[:,None]*x)
    return v@w, v@(-w*x)
def beta(t):
    s=.5+1j*t
    return (alt(np.array([s]),4)[0][0]*np.exp(1j*((s/2)*np.log(4/np.pi)+loggamma((1+s)/2)).imag)).real
for q in (1,4):
    h=36
    if q==1:
        gam=[float(mp.im(mp.zetazero(j))) for j in range(1,6)]
    else:
        gam=[brentq(beta,t,t+.1) for t in np.arange(0,h,.1) if beta(t)*beta(t+.1)<0]
    print(q,'positive ordinates',np.round(gam,7))
    rho=.5+1j*np.r_[gam, -np.array(gam)]
    A=512
    n=np.arange(64*A)
    v=lam(64*A)*np.exp(-n/A)*np.take([1] if q==1 else [0,1,0,-1],n%q)
    t=np.linspace(-h,h,7201)
    s=.25+1j*t
    y,dy=alt(s,q)
    d=-dy/y
    if q==1:d+=np.log(2)*2**(1-s)/(1-2**(1-s))
    for b in (0,.5,1.5):
        z=(1-1j*b)/A
        direct=sum(v*np.exp(1j*n*b/A))
        poles=int(q==1)/z-sum(np.exp(loggamma(rho)-rho*np.log(z)))
        rem=simpson(np.exp(loggamma(s)-s*np.log(z))*d,x=t)/(2*np.pi)
        assert abs(direct-poles)>0.7 and abs(direct-poles-rem)<2e-8,(q,b)
        print('2pi M beta, direct, |residual before/after contour|',b,complex(direct),abs(direct-poles),abs(direct-poles-rem))
