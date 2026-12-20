# Ceiling of Du's tree when the stopping plan beta is re-optimised (charges fixed).
import numpy as np, json, sys, time
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix
words=open("words.txt").read().split("\n"); n=len(words)
raw=np.load("raw.npy")            # conditional moves, diagonal = leaf charge
Q=[60480478,45500000,35420000,29259000]
def diag(u):
    st=el=0
    for v in u: el+=(18,14,11,9)[st]; st=max(st,int(v))
    return (el*1e6+Q[st])/18e6
pref=sorted({w[:k] for w in words for k in range(1,len(w))})
ids=[np.array([i for i,w in enumerate(words) if w.startswith(u)]) for u in pref]
du=np.array([diag(u) for u in pref]); P=len(pref)
A=lil_matrix((n,P))
for k,u in enumerate(pref):
    A[ids[k],k]=1
A=csr_matrix(A)
dub=json.load(open("beta.json")); b0=np.array([dub.get(u,0)/1e10 for u in pref])
def Cmat(beta):
    C=raw.copy()
    for k in np.flatnonzero(beta>0):
        ix=np.ix_(ids[k],ids[k]); C[ix]+=beta[k]*(du[k]-raw[ix])
    return C
def coeffs(x):
    base=x@raw@x
    g=np.array([ (x[I].sum())**2*du[k]-x[I]@raw[np.ix_(I,I)]@x[I] for k,I in enumerate(ids)])
    return base,g
def pfw(C,x,iters=30000):
    Cx=C@x
    for _ in range(iters):
        g=2*Cx; s=g.argmin(); S=np.flatnonzero(x>0); a=S[g[S].argmax()]
        gap=g[a]-g[s]
        if gap<1e-11: break
        dCd=C[s,s]-2*C[s,a]+C[a,a]
        gam=x[a] if dCd<=0 else min(x[a],gap/(2*dCd))
        x[s]+=gam;x[a]-=gam;Cx+=gam*(C[:,s]-C[:,a])
    return x,x@Cx
rng=np.random.default_rng(0)
laws=[np.load("xbest.npy")]
cuts=[coeffs(laws[0])]
beta=b0; T=time.time()
for rnd in range(int(sys.argv[1])):
    # LP: max t s.t. t <= base_k + g_k.beta ; A beta <= 1 ; beta>=0
    K=len(cuts)
    c=np.r_[np.zeros(P),-1.0]
    Aub=np.vstack([np.c_[-np.array([g for _,g in cuts]),np.ones(K)]])
    bub=np.array([b for b,_ in cuts])
    from scipy.sparse import hstack,vstack
    Aall=vstack([csr_matrix(Aub),hstack([A,csr_matrix((n,1))])])
    res=linprog(c,A_ub=Aall,b_ub=np.r_[bub,np.ones(n)],bounds=[(0,None)]*P+[(None,None)],method="highs")
    beta=res.x[:P]; tLP=res.x[P]
    C=Cmat(beta)
    found=[]
    starts=[l.copy() for l in laws[-3:]]+[None]*6
    for x in starts:
        if x is None:
            k=rng.integers(2,80); idx=rng.choice(n,k,replace=False); x=np.zeros(n); x[idx]=rng.dirichlet(np.ones(k))
        x,f=pfw(C,x); found.append((f,x))
    f,x=min(found,key=lambda z:z[0])
    laws.append(x); cuts.append(coeffs(x))
    print(rnd,"LP upper",round(tLP,6),"local min",round(f,6),"days",round(1+.75*f,6),"cuts",len(cuts),round(time.time()-T),flush=True)
    np.save("beta_best.npy",beta)
