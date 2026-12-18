
import itertools, sys, math, time
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
from math import comb

def Fcnt(n,k,m,t): return sum(comb(m,j)*comb(n-m,k-j) for j in range(t,min(m,k)+1))
def steps(n,k):
    c=[(Fraction(m,t),Fcnt(n,k,m,t),m,t) for m in range(1,n+1) for t in range(1,min(m,k)+1)]
    c.sort()
    res=[];best=0
    for h,v,m,t in c:
        if v>best:
            if res and res[-1][0]==h: res[-1]=(h,v,m,t)
            else: res.append((h,v,m,t))
            best=v
    return res

def setup(n,k):
    sets=list(itertools.combinations(range(n),k))
    order=sorted(sets,key=lambda s:(sum(s),s))
    pos={s:p for p,s in enumerate(order)}
    up=[[] for _ in order]
    for s in order:
        for p,j in enumerate(s):
            if j>0 and (j-1) not in s:
                t=tuple(sorted(s[:p]+(j-1,)+s[p+1:]))
                up[pos[s]].append(pos[t])
    down=[[] for _ in order]
    for i in range(len(order)):
        for j in up[i]: down[j].append(i)
    return order,up,down

def tau_lp(n,order,inc):
    m=len(inc)
    A=np.zeros((m,n))
    for r,i in enumerate(inc):
        for j in order[i]: A[r,j]=-1
    res=linprog(np.ones(n),A_ub=A,b_ub=-np.ones(m),bounds=[(0,None)]*n,method='highs')
    y=-res.ineqlin.marginals
    return res.fun,res.x,y

def certify_lower(n,order,inc,y,H):
    yq=[Fraction(float(v)).limit_denominator(10**4) if v>1e-12 else Fraction(0) for v in y]
    load=[Fraction(0)]*n
    for r,i in enumerate(inc):
        if yq[r]:
            for j in order[i]: load[j]+=yq[r]
    mx=max(load+[Fraction(1)])
    tot=sum(yq)/mx
    return tot>=H

def search(n,k,N,H):
    order,up,down=setup(n,k)
    M=len(order)
    state=[0]*M
    dead=[False]*M
    stats={'nodes':0,'lp':0,'ambig':0,'pruned_lp':0}
    found=[]
    Hf=float(H)
    sys.setrecursionlimit(100000)
    def rec(p,ninc,ndead,wit):
        stats['nodes']+=1
        if found: return
        if ninc>=N:
            found.append([i for i in range(M) if state[i]==1]); return
        if ninc + (M-p) - ndead < N: return
        if dead[p]:
            rec(p+1,ninc,ndead-1,wit); return
        canin = all(state[j]==1 for j in up[p])
        if canin:
            state[p]=1
            w=wit
            if sum(wit[j] for j in order[p])<1-1e-9:
                inc=[i for i in range(p+1) if state[i]==1]
                stats['lp']+=1
                val,x,y=tau_lp(n,order,inc)
                if val>=Hf-1e-9 and certify_lower(n,order,inc,y,H):
                    w=None; stats['pruned_lp']+=1
                else:
                    if val>=Hf-1e-9: stats['ambig']+=1
                    w=x
            if w is not None:
                rec(p+1,ninc+1,ndead,w)
            state[p]=0
        # exclude p
        state[p]=-1
        # mark down-closure dead
        newly=[]
        stack=list(down[p])
        while stack:
            q=stack.pop()
            if not dead[q]:
                dead[q]=True; newly.append(q); stack.extend(down[q])
        rec(p+1,ninc,ndead+len(newly),wit)
        for q in newly: dead[q]=False
        state[p]=0
    rec(0,0,0,np.zeros(n))
    return order,stats,found
