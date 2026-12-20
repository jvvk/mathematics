# local minimisation of x^T C x over the simplex: pairwise Frank-Wolfe from many starts
import numpy as np, sys
C=np.load("C.npy")*1e10; n=len(C); words=open("words.txt").read().split("\n")
rng=np.random.default_rng(int(sys.argv[1]))
def pfw(x,iters=20000):
    Cx=C@x; f=x@Cx
    for k in range(iters):
        g=2*Cx; s=g.argmin(); S=np.flatnonzero(x>0); a=S[g[S].argmax()]
        gap=g[a]-g[s]
        if gap<1e-12: break
        dCd=C[s,s]-2*C[s,a]+C[a,a]
        gam=x[a] if dCd<=0 else min(x[a],gap/(2*dCd))
        x[s]+=gam; x[a]-=gam; Cx+=gam*(C[:,s]-C[:,a]); f=x@Cx
    return x,f
best=None
for trial in range(int(sys.argv[2])):
    k=rng.integers(2,60); idx=rng.choice(n,k,replace=False)
    x=np.zeros(n); x[idx]=rng.dirichlet(np.ones(k))
    if trial==0: x=np.ones(n)/n
    x,f=pfw(x)
    if best is None or f<best[0]: best=(f,x.copy())
    print(trial,round(f,6),"support",(x>1e-9).sum(),flush=True)
f,x=best; print("BEST",f,"days",1+0.75*f)
o=np.argsort(-x)[:25]; print([(words[i],round(x[i],4)) for i in o])
np.save("xbest.npy",x)
