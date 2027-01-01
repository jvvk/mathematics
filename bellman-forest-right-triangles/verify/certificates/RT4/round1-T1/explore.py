import numpy as np
from scipy.optimize import differential_evolution,minimize
R=np.sqrt(3)
N=np.array([-1,-1j*R,1+1j*R])
def test(z,detail=False):
    i,j=np.triu_indices(len(z),1); w=z[j]-z[i]
    a=1j*w/abs(w)
    a=(np.r_[a,-a][:,None]*(abs(N)/N)).ravel()
    h=(np.conj(a[:,None,None]*N[None,:,None])*z).real
    d=h.max(axis=2).sum(axis=1)
    if detail:
        for i in d.argsort()[:min(len(d),17)]:
            print(i,np.round(np.angle(a[i],deg=True),4),h[i].argmax(axis=1),np.round(d[i],8))
    return R*abs(np.diff(z)).sum()/d.min()
def path(x):
    n=(len(x)//2)
    w=np.r_[1,x[:n]]*np.exp(1j*np.r_[0,x[n:]])
    return np.r_[0,w.cumsum()]/sum(abs(w))
def run(n,seed):
    f=lambda x:test(path(x))
    res=differential_evolution(f,[(.01,6)]*n+[(-3,3)]*n,tol=1e-8,seed=seed,popsize=10,maxiter=400)
    z=path(res.x)
    print(n+1,seed,f(res.x),z*f(res.x),np.angle(np.diff(z),deg=True),flush=True)
    test(z*f(res.x),True)
if __name__=='__main__':
    for n in [1,2,3,4,5]:
        for i in range(3):run(n,i)
