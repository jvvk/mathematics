import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
import sys, itertools, random
from zt import *
def logconcave(p): return all(p[k]*p[k]>=p[k-1]*p[k+1] for k in range(1,len(p)-1))
def T(s,r): return root([root([LEAF]*r)]*s)
# 1. exhaustive: all rooted trees with <= N vertices via level sequences (Beyer-Hedetniemi successor)
def rooted_trees(n):
    L=list(range(n))
    while True:
        yield L
        p=n-1
        while p>0 and L[p]==1: p-=1
        if p==0: return
        q=p-1
        while L[q]!=L[p]-1: q-=1
        L=L[:]
        for i in range(p,n): L[i]=L[i-(p-q)]
def ab_from_levels(L):
    st=[]  # stack of (level, children list)
    for lev in L+[0]:
        while st and st[-1][0]>=lev and not (lev==0 and len(st)==1 and st[-1][0]==0 and False):
            l,ch=st.pop(); t=root(ch)
            if not st: return t
            st[-1][1].append(t)
        st.append((lev,[]))
# 2. non-log-concave library from T_{s,r} and mixed depth-2 trees
NL={}
for r in range(1,24):
    for s in range(1,90):
        z=Z(T(s,r))
        if not unimodal(z): print("NONUNIMODAL T",s,r)
        if not logconcave(z): NL[("T",s,r)]=z
print("non-LC T_{s,r} found (r<24,s<90):",len(NL), sorted(NL)[:8])
random.seed(7)
for it in range(4000):
    kinds=random.randint(2,3)
    ch=[]
    desc=[]
    for _ in range(kinds):
        r=random.randint(0,22); m=random.randint(1,40); ch+= [root([LEAF]*r)]*m; desc.append((m,r))
    t=root(ch)
    if random.random()<0.3:
        m=random.randint(1,6); t=root([t]*m+[LEAF]*random.randint(0,5)); desc.append(("up",m))
    z=Z(t)
    if not unimodal(z): print("NONUNIMODAL mixed",desc)
    if not logconcave(z) and len(NL)<260: NL[("M",tuple(desc))]=z
print("non-LC library size",len(NL)); sys.stdout.flush()
keys=sorted(NL,key=str); random.seed(3); keys=random.sample(keys,110); bad=0
for i in range(len(keys)):
    for j in range(i,len(keys)):
        p=pmul(NL[keys[i]],NL[keys[j]])
        if not unimodal(p): bad+=1; print("NONUNIMODAL PRODUCT",keys[i],keys[j],viol(p)); sys.stdout.flush()
print("pair products tested:",len(keys)*(len(keys)+1)//2,"nonunimodal:",bad)
