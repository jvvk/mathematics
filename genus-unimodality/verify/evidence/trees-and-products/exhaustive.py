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
N=int(sys.argv[1]) if len(sys.argv)>1 else 13
nonlc=0; lib={}
for n in range(2,N+1):
    cnt=0; bad=0
    for L in rooted_trees(n):
        z=tuple(Z(ab_from_levels(L))); cnt+=1
        if not unimodal(z): bad+=1; print("NONUNIMODAL tree",L,z)
        if not logconcave(z): nonlc+=1
        if n<=11: lib[z]=1
    print("n=%d rooted trees=%d nonunimodal=%d (cumulative non-LC=%d)"%(n,cnt,bad,nonlc)); sys.stdout.flush()
