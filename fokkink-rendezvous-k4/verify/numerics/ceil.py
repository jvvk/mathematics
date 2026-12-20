# Ceiling (max over stopping plan, min over laws) for a tree, optionally refined.
# usage: ceil.py ROUNDS REFINE_DEPTH TAG [lawfile ...]
import numpy as np, json, sys, time, ctypes as ct
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix, hstack, vstack
rounds,depth,tag=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
words=open("words.txt").read().split("\n")
import os
Q=[int(v) for v in os.environ.get("QCH","60480478,45500000,35420000,29259000").split(",")]
def kids(u): return "0123"[:min(4,2+max(map(int,u)))]
if depth:
    L=[np.load(f) for f in sys.argv[4:]]
    hot={words[i] for x in L for i in np.flatnonzero(x>1e-6)}
    new=[]
    for w in words:
        if w in hot:
            fr=[w]
            for _ in range(depth): fr=[u+a for u in fr for a in kids(u)]
            new+=fr
        else: new.append(w)
    words=new
n=len(words); print("leaves",n,flush=True)
lib=ct.CDLL("./joint.so"); lib.costs.restype=None
h=max(map(len,words)); ch=np.full((n,h),-1,np.int8)
for i,w in enumerate(words): ch[i,:len(w)]=list(map(int,w))
raw16=np.empty((n,n),np.int16); lib.costs(n,h,ch.ctypes.data_as(ct.c_void_p),raw16.ctypes.data_as(ct.c_void_p))
raw=raw16.astype(np.float64)/18; del raw16
def diag(u):
    st=el=0
    for v in u: el+=(18,14,11,9)[st]; st=max(st,int(v))
    return (el*1e6+Q[st])/18e6
np.fill_diagonal(raw,[diag(w) for w in words])
pref=sorted({w[:k] for w in words for k in range(1,len(w))})
ord_=np.argsort(words,kind="stable"); sw=[words[i] for i in ord_]
import bisect
ids=[]
for u in pref:
    a=bisect.bisect_left(sw,u); b=bisect.bisect_left(sw,u+"~"); ids.append(np.sort(ord_[a:b]))
du=np.array([diag(u) for u in pref]); P=len(pref)
rowsA=np.concatenate(ids); colsA=np.concatenate([[k]*len(I) for k,I in enumerate(ids)])
A=csr_matrix((np.ones(len(rowsA)),(rowsA,colsA)),shape=(n,P))
dub=json.load(open("beta.json")); beta=np.array([dub.get(u,0)/1e10 for u in pref])
def Cmat(beta):
    C=raw.copy()
    for k in np.flatnonzero(beta>1e-12):
        ix=np.ix_(ids[k],ids[k]); C[ix]+=beta[k]*(du[k]-raw[ix])
    return C
def coeffs(x):
    g=np.zeros(P); s=np.flatnonzero(x>0)
    for k,I in enumerate(ids):
        J=I[x[I]>0]
        if len(J): g[k]=x[J].sum()**2*du[k]-x[J]@raw[np.ix_(J,J)]@x[J]
    return x[s]@raw[np.ix_(s,s)]@x[s],g
def pfw(C,x,iters=40000):
    Cx=C@x
    for _ in range(iters):
        g=2*Cx; s=g.argmin(); S=np.flatnonzero(x>0); a=S[g[S].argmax()]
        gap=g[a]-g[s]
        if gap<1e-11: break
        dCd=C[s,s]-2*C[s,a]+C[a,a]
        gam=x[a] if dCd<=0 else min(x[a],gap/(2*dCd))
        x[s]+=gam;x[a]-=gam;Cx+=gam*(C[:,s]-C[:,a])
    return x,x@Cx
rng=np.random.default_rng(1); laws=[]; cuts=[]; T=time.time(); center=beta.copy(); box=0.05; bestlow=-1
for rnd in range(rounds):
    C=Cmat(beta); found=[]
    for x in [l.copy() for l in laws[-4:]]+[None]*6:
        if x is None:
            k=rng.integers(2,80); idx=rng.choice(n,k,replace=False); x=np.zeros(n); x[idx]=rng.dirichlet(np.ones(k))
        found.append(pfw(C,x))
    x,f=min(found,key=lambda z:z[1]); laws.append(x); cuts.append(coeffs(x))
    if f>bestlow: bestlow=f; center=beta.copy(); np.save(f"beta_{tag}.npy",beta)
    K=len(cuts)
    Aub=csr_matrix(np.c_[-np.array([g for _,g in cuts]),np.ones(K)])
    lo=np.maximum(center-box,0); hi=center+box
    res=linprog(np.r_[np.zeros(P),-1.0],A_ub=vstack([Aub,hstack([A,csr_matrix((n,1))])]),
                b_ub=np.r_[[b for b,_ in cuts],np.ones(n)],bounds=list(zip(lo,hi))+[(None,None)],method="highs")
    # unboxed LP value = valid ceiling
    res2=linprog(np.r_[np.zeros(P),-1.0],A_ub=vstack([Aub,hstack([A,csr_matrix((n,1))])]),
                b_ub=np.r_[[b for b,_ in cuts],np.ones(n)],bounds=[(0,None)]*P+[(None,None)],method="highs")
    beta=res.x[:P]
    print(rnd,"ceiling<=",round(res2.x[P],6),"days",round(1+.75*res2.x[P],5),"| best plan local-min",round(bestlow,6),"days",round(1+.75*bestlow,5),round(time.time()-T),flush=True)
    np.save(f"law_{tag}_{rnd}.npy",x)
