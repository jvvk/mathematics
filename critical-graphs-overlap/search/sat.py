"""Search for a counterexample. H = complement: K_{r+1}-free, every non-edge closes a K_{r+1}, no universal vertex, no two disjoint r-cliques."""
import sys,itertools as I,time
from pysat.solvers import Cadical153
from threading import Timer
r,n=int(sys.argv[1]),int(sys.argv[2]); S=Cadical153(); c=0
def new():
    global c; c+=1; return c
e={frozenset(p):new() for p in I.combinations(range(n),2)}
def cl(X): return [e[frozenset(p)] for p in I.combinations(X,2)]
K={}
for X in I.combinations(range(n),r):
    k=new(); K[X]=k; S.add_clause([k]+[-x for x in cl(X)])
    for x in cl(X): S.add_clause([-k,x])
for X in I.combinations(range(n),r+1): S.add_clause([-K[Y] for Y in list(I.combinations(X,r))[:2]]+[-e[frozenset((X[0],X[1]))]] ) if False else S.add_clause([-x for x in cl(X)])
for X in K:
    for Y in I.combinations([v for v in range(n) if v not in X],r):
        if X<Y: S.add_clause([-K[X],-K[Y]])
for u,w in I.combinations(range(n),2):
    L=[]
    for Q in I.combinations([v for v in range(n) if v not in(u,w)],r-1):
        q=new(); L.append(q); S.add_clause([-q,K[tuple(sorted(Q+(u,)))]]); S.add_clause([-q,K[tuple(sorted(Q+(w,)))]])
    S.add_clause([e[frozenset((u,w))]]+L)
for v in range(n): S.add_clause([-e[frozenset((v,w))] for w in range(n) if w!=v])
# WLOG 0..r-1 is a clique, and r is a non-neighbour of 0 adjacent to 1..r-1
for x in cl(range(r)): S.add_clause([x])
S.add_clause([-e[frozenset((0,r))]])
for i in range(1,r): S.add_clause([e[frozenset((i,r))]])
t=time.time(); a=S.solve(); print(r,n,'COUNTEREXAMPLE' if a else 'none',round(time.time()-t,1),flush=True)
if a:
    m=set(x for x in S.get_model() if x>0); print([tuple(sorted(p)) for p in e if e[p] in m])
