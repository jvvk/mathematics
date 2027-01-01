"""Lift group of the homology cover X_m of K4 (A=Z_m^3, basis z,x,y; voltages 30->z, 02->x, 13->y, tree 0-1-2-3),
built as permutations of the 4m^3 cover vertices. Then Cay(G,{a,b,b^-1}) for generating pairs, CP-SAT directly."""
import itertools, random, sys
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from cay_sat import order, generated, ham
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

def cover(m):
    V=[(i,t) for i in range(4) for t in itertools.product(range(m),repeat=3)]
    vol={}
    def setv(u,v,t):vol[(u,v)]=t;vol[(v,u)]=tuple((-c)%m for c in t)
    for u,v in [(0,1),(1,2),(2,3)]:setv(u,v,(0,0,0))
    setv(3,0,(1,0,0));setv(0,2,(0,1,0));setv(1,3,(0,0,1))
    adj={}
    for (i,t) in V:
        adj[(i,t)]=[(j,tuple((t[k]+vol[(i,j)][k])%m for k in range(3))) for j in range(4) if j!=i]
    return V,adj
def lifts(m):
    V,adj=cover(m); idx={v:n for n,v in enumerate(V)}; out=set()
    base=(0,(0,0,0))
    for p in itertools.permutations(range(4)):
        # even perms only
        inv=sum(1 for i in range(4) for j in range(i+1,4) if p[i]>p[j])
        if inv%2:continue
        for t in itertools.product(range(m),repeat=3):
            img={base:(p[0],t)};fr=[base];ok=True
            while fr and ok:
                u=fr.pop()
                for w in adj[u]:
                    cand=[x for x in adj[img[u]] if x[0]==p[w[0]]]
                    if len(cand)!=1:ok=False;break
                    if w in img:
                        if img[w]!=cand[0]:ok=False;break
                    else:img[w]=cand[0];fr.append(w)
            if ok and len(img)==len(V):out.add(tuple(idx[img[v]] for v in V))
    return sorted(out)
if __name__=='__main__':
    rnd=random.Random(2)
    for m in [int(x) for x in sys.argv[1:]]:
        G=lifts(m); n=len(G); assert n==12*m**3,(n,m)
        e=tuple(range(len(G[0]))); mul=lambda x,y:tuple(x[y[i]] for i in range(len(y)))  # x*y = x after y
        inv=[x for x in G if x!=e and mul(x,x)==e]; tri=[x for x in G if x!=e and mul(x,mul(x,x))==e]
        exhaust = n<=96
        pairs=[(a,b) for a in inv for b in tri] if exhaust else None
        res={};done=0
        it = pairs if exhaust else iter(lambda:(rnd.choice(inv),rnd.choice(tri)),None)
        tries=0
        for a,b in it:
            tries+=1
            if not exhaust and (done>=8 or tries>5000):break
            if not generated([a,b],mul,e,n):continue
            done+=1; r=ham(G,mul,a,b); res[r]=res.get(r,0)+1
        print('lift m',m,'|G|',n,'exhaustive' if exhaust else 'random','generating pairs',done,res,flush=True)
