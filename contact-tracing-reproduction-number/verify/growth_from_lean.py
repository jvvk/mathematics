"""Evaluate R* from the Lean definitions prob, noDiag, surv, total, survive and rStar, copied here by hand, and compare with
explore.growth at four points. This is a numerical comparison; nothing is read from the Lean files."""
import sys
import numpy as np
from math import sqrt
from scipy.optimize import brentq
from explore import growth
def grid(L,n=60,first=.02):
    ed=[0.,first]
    while ed[-1]<L: ed.append(ed[-1]*1.5)
    x,w=np.polynomial.legendre.leggauss(12)
    T=np.concatenate([(h-l)/2*x+(h+l)/2 for l,h in zip(ed,ed[1:])]); W=np.concatenate([(h-l)/2*w for l,h in zip(ed,ed[1:])])
    return T,W
def run(B,g,d,p,K=1500):
    b=B*p; s=b+g+d; D=sqrt(s*s-4*b*g)
    def prob(t):                       # rows k = 0..K, columns t; the Lean definition of prob
        E=np.exp(-D*t); q=(D+s)+(D-s)*E; r=2*b*(1-E)/q; A=4*D*D*E/q**2
        P=np.empty((K+1,len(t))); P[0]=2*g*(1-E)/q; P[1]=A
        for k in range(2,K+1): P[k]=P[k-1]*r
        return P
    k=np.arange(K+1)[:,None]
    noDiag=lambda t: prob(t).sum(0)
    T,W=grid(300/D); PT=prob(T); m=(k*PT).sum(0)
    F=lambda a: B*(1-p)*np.sum(W*np.exp(-a*T)*m)-1
    al=brentq(F,-.9*D,B+1)
    A,WA=grid(40/(g+d)); gA=noDiag(A)
    x,w=np.polynomial.legendre.leggauss(40)
    surv=np.array([np.exp(-(g+d)*a-b*np.sum(w*a/2*(1-noDiag(a/2*(x+1))))) for a in A])
    wk=(k*PT*np.exp(-al*T)*W).sum(1)   # integral of exp(-al t) k P_k
    tot=lambda f: f(1)+b*sum(wk[j]*f(j+1) for j in range(1,K+1))
    one=1+b*wk.sum()
    S=np.array([sv*(1+b*np.sum(wk*gg**np.arange(K+1)))/one for sv,gg in zip(surv,gA)])
    return al,B*np.sum(WA*S)
for q in [(3,1,.1,.5),(3,.05,1,.3),(.75,.25,.05,.3),(1,1,1,.3)]:
    a,r=run(*q); a2,r2,_=growth(*q); print(q,"alpha %.6f %.6f"%(a,a2),"R* %.5f %.5f"%(r,r2))
    if not (abs(a-a2)<1e-5 and abs(r-r2)<1e-4): sys.exit('FAIL: disagreement or not a number')
