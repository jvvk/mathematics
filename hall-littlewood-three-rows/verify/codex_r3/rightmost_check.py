import sys as _sys
if _sys.flags.optimize:
    print("REFUSED: run without python -O (checks use assert)"); _sys.exit(2)
"""Compare the actual lexicographic rightmost-rise process with stage formulas."""
from collections import defaultdict
from heapq import heapify,heappop,heappush
from three_rows import *

def children(a,i):
    s,r=a[i:i+2];m,odd=divmod(r-s,2)
    yield a[:i]+(r,s)+a[i+2:],T
    for l in range(1,m+1 if odd else m):
        yield a[:i]+(r-l,s+l)+a[i+2:],T**(l+1)-T**(l-1)
    if not odd:yield a[:i]+(r-m,s+m)+a[i+2:],T**m-T**(m-1)

def check(mu):
    m,k,j=mu
    states={}
    for a in range(k+j+1):
        for d in range(j+1):
            vec=(m+a,k-a+d,j-d)
            p=P(a,d)
            if p:states[vec]=p
    heap=list(states);heapify(heap);queued=set(heap)
    popped=0;neg_updates=0;types=[0,0,0]
    finals={}
    while heap:
        vec=heappop(heap);p=states.pop(vec);queued.remove(vec)
        popped+=1
        assert positive(p),('process',mu,vec,p)
        i=next((i for i in [1,0] if vec[i]<vec[i+1]),None)
        if i==1:
            want=P(vec[0]-m,j-vec[2]);types[0]+=1
        elif i==0:
            want=suffix(vec[0]-m,vec[1],vec[2],j,True);types[1]+=1
        else:
            want=coefficient(mu,vec,True);types[2]+=1
        assert p==want,('formula',mu,vec,p,want)
        if i is None:
            finals[vec]=p;continue
        for child,coef in children(vec,i):
            if child[2]<0 or child[1]+child[2]<0:continue
            new=states.get(child,Z)+p*coef
            if not positive(new):neg_updates+=1
            states[child]=new
            if child not in queued:heappush(heap,child);queued.add(child)
    return popped,neg_updates,types
if __name__=='__main__':
    cols=states=neg=0;types=[0,0,0]
    for n in range(3,22):
        for mu in hl.partitions(n):
            if len(mu)!=3:continue
            s,g,ty=check(mu);cols+=1;states+=s;neg+=g;types=[a+b for a,b in zip(types,ty)]
    print('Rightmost processed-weight formulas: columns=',cols,'states=',states,'negative processed=0, mismatches=0, negative partial updates=',neg,'types=',types)
