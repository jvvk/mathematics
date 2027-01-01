import numpy as np
from scipy.optimize import differential_evolution, minimize
def score(z,t,mirror=False,detail=False):
    s,c=np.sin(t),np.cos(t)
    N=np.array([-1j*s,c,-c+1j*s])
    i,j=np.triu_indices(len(z),1)
    w=z[j]-z[i]
    a=1j*w/(abs(w)+1e-100)
    a=(np.r_[a,-a][:,None]*(abs(N)/N)).ravel()
    h=(np.conj(a[:,None,None]*N[None,:,None])*z).real
    d=h.max(axis=2).sum(axis=1)
    if detail:
        print([(round(float(np.angle(a[i],deg=True)),5),round(float(d[i]/(s*c)),7)) for i in d.argsort()[:6]])
    best=d.min()
    if mirror: best=min(best,s*c*abs(np.diff(z)).sum()/score(z.conj(),t))
    return s*c*abs(np.diff(z)).sum()/best
def run(t,mirror=False,n=3):
    def path(x):
        if n==3:
            v=x[0]+1j*x[1]
            return np.array([0,v,1,1+v])
        return np.r_[0,np.cumsum(np.r_[1,x[:n-1]]*np.exp(1j*np.r_[0,x[n-1:]]))]
    f=lambda x:score(path(x),np.deg2rad(t),mirror)
    b=[(-.7,.7),(-.75,.75)] if n==3 else [(.03,6)]*(n-1)+[(-3,3)]*(n-1)
    res=differential_evolution(f,b,seed=1,tol=1e-9,popsize=8,maxiter=240)
    z=path(res.x)
    z*=f(res.x)/abs(np.diff(z)).sum()
    print(t,mirror,round(f(res.x),9),z[1:].round(6),np.angle(np.diff(z),deg=True).round(4),flush=True)
    score(z,np.deg2rad(t),mirror,True)
if __name__=='__main__':
    for m in [False,True]:
        for t in [45,42,40,35,32,30,28,25,20,15,10]:run(t,m)
