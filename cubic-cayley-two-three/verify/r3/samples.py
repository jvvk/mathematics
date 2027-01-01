from math import gcd
import verify as v
from seam import tree
from itertools import combinations
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

def example(n,k,d,t,c):
    m=n*d
    def red(i,j,l=0):
        p,j=divmod(j,n)
        q,i=divmod(i+p*n*t,m)
        return (i,j,(l+c*p+q*(m*(m-1)//2))%k)
    def step(g,a):
        i,j,l,b=g
        sign=1-2*b
        return (*red(i+sign*(a==1),j+sign*(a==2),l+sign*i*(a==2)),1-b)
    size=2*n*m*k
    if n%2:
        def ix(i,j):
            return red(i,j)[:2]
        # choose d translates via direct search
        for L in combinations(range(d),d//2):
            edges=[(i,(i+x)%d) for i in L for x in [1,t]]
            A={0}
            for _ in range(d):
                for i,j in edges:
                    if i in A or j in A:A.update((i,j))
            if len(A)==d:break
        F={ix(i+x*n,j) for x in range(d) for i,j in tree(n)}
        F.update(ix(n//2+x*n,n-1) for x in L)
        # perimeter via symmetric difference, label by white start and edge colour
        boundary=set()
        for i,j in F:
            g=i,j,0,0
            for a in (0,1,2,0,1,2):
                h=step(g,a)
                boundary.symmetric_difference_update([((h if g[3] else g)[:2],a)])
                g=h
        def moves(g):
            for a in range(3):
                h=step(g,a)
                if ((h if g[3] else g)[:2],a) in boundary:yield h
        start=(0,0,0,0)
        tag='tree'
    else:
        w=n*gcd(d,2*t-1)
        h=w//2
        block=[0,1]*(h-1)+[0,2]+[1,0]*(h-1)+[1,2]
        cycles=[]
        for z in range(k):
            A=[]
            g=(0,0,z,0)
            while True:
                for a in block:
                    A.append(g);g=step(g,a)
                if g==A[0]:break
            if any(g in B for B in cycles):break
            cycles.append(A)
        assert len(A)*len(cycles)==size
        nbr={}
        for A in cycles:
            for i,x in enumerate(A):nbr[x]={A[i-1],A[(i+1)%len(A)]}
        R=len(A)//(2*w)
        E=cycles[0].index((0,0,h%k,0))//(2*w)
        J=cycles[0].index((*red(h,0),0))//(2*w)
        turn=0
        if J>(E-J)%R:
            turn=w
            cycles.reverse()
            J=(E-J)%R
        tag=(R,E,J,len(cycles))
        if len(cycles)>1:
            for ix,(T,l) in enumerate(v.options(R,E,J)):
                base=v.data((R,E,J),ix)
                if v.stable(base,[]) and v.good(*base):break
            else:raise ValueError(tag)
            for i in range(len(cycles)-1):
                for C in v.pattern(R,E,J,[t+i*l for t in T],w):
                    P=[cycles[i+a][(x+turn)%len(A)] for a,x in C]
                    for x,y in zip(P[1::2],P[2::2]+P[:1]):
                        nbr[x].remove(y);nbr[y].remove(x)
                    for x,y in zip(P[::2],P[1::2]):
                        nbr[x].add(y);nbr[y].add(x)
        def moves(g):return nbr[g]
        start=A[0]
    seen=set()
    prev=None
    g=start
    while g not in seen:
        seen.add(g)
        x,y=moves(g)
        assert x!=y and (prev==None or prev in [x,y])
        assert {x,y}<={step(g,a) for a in range(3)}
        prev,g=g,y if x==prev else x
    assert g==start and len(seen)==size,(len(seen),size)
    print(n,k,d,t,c,tag,size)
if __name__=='__main__':
 for n,k,d,t in [(3,3,1,0),(5,5,3,2),(7,7,7,3),(9,9,13,4),(5,5,19,8),(2,2,1,0),(6,6,1,0),(8,4,1,0),(8,8,1,0),(10,5,3,2),(12,12,3,2),(4,2,7,3),(4,4,7,5),(8,8,13,4),(12,6,21,5),(16,16,19,8),(18,9,1,0)]:
    example(n,k,d,t,((1-t)*(n*(n-1)//2))%k)
 for k in (3,6,12):
    n=12
    example(n,k,3,2,(n//2+k//3)%k)
