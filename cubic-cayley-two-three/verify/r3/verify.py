"""Run without -O. No third-party modules."""
from math import gcd
from fractions import Fraction
from collections import Counter
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

assert __debug__

def parameters(kind,j,u):
    if kind==0:return 2*(j+u),0,j
    e=2*(j+u)
    return 2*e,e,j+(kind-1)*e

def options(R,E,J):
    if not E:
        yield (0,1,R-2),R-4
        yield (0,1),8
        yield (0,1),2*J+2
    elif J>E:
        j=J-E
        for l in (R,4*j+2,4*j,14):
            yield (0,1,3),l
            yield (0,1,R+6),l
    else:
        yield (0,1,2*J-1),-2
        for l in (R-4,R,6*J-R,6*J-R+2):
            yield (0,1,R+4*J+3),l
            yield (0,1,R-2*J+3),l
        for l in (R+2*J,2*J+2):
            yield (0,2,2*J),l

def pattern(R,E,J,T,w=4):
    L=[]
    e=2*w*E
    for i in T:
        a=i%2
        b=1-a
        p=2*w*(J if a==0 else E-J)+w-1
        C=[(a,0),(a,p),(a,p-1),(b,p-2*w+2+e),(b,p-2*w+1+e),(b,-1),
           (b,0),(b,p),(b,p+1),(b,2*w-1+e),(b,2*w-2+e),(a,1)]
        L.append([(t,x+i*w) for t,x in C])
    return L

def data(params,index):
    R,E,J=params
    T,l=list(options(*params))[index]
    assert l%2==0
    L=pattern(R,E,J,T)
    U=pattern(R,E,J,[i+l for i in T])
    return (8*R,L,U)

def positions(d):
    n,L,U=d
    # First sheet, interior sheet, last sheet
    a=[x for C in L for t,x in C if t==0]
    b=[x for C in L for t,x in C if t==1]
    return [a,b+[x for C in U for t,x in C if t==0],b]

def stable(base,rays):
    n=base[0]
    for H,*directions in zip(positions(base),*(positions(r) for r in rays)):
        order=sorted(range(len(H)),key=lambda i:H[i]%n)
        if len(set(x%n for x in H))!=len(H):return False
        for A,r in zip(directions,rays):
            m=r[0]
            D=[A[i]-H[i]-(H[i]//n)*(m-n) for i in order]
            if D[0]<0 or D[-1]>m-n or D!=sorted(D):return False
    return True

def trace(n,left,right,M):
    # Two matchings on cut ends and port labels (-1,-2,...).
    chord={}
    removed={}
    ports=0
    for side,L in enumerate((left,right)):
        for C in L:
            C=[(t,x%n) for t,x in C]
            for (t,x),(s,y) in zip(C[1::2],C[2::2]+C[:1]):
                assert s==t and (x-y)%n in (1,n-1)
                if t!=side:
                    assert x not in removed and y not in removed
                    removed[x]=y;removed[y]=x
            for (t,x),(s,y) in zip(C[::2],C[1::2]):
                if t==s==side:continue
                if t!=s:
                    if t==side:x=y
                    ports+=1
                    y=-ports
                assert x not in chord and y not in chord
                chord[x]=y;chord[y]=x
        if side==0:assert ports==len(M)
    H=sorted(removed)
    assert len(H)>=4
    arcs={}
    for x,y in zip(H,H[1:]+H[:1]):
        if removed[x]!=y:
            arcs[x]=y;arcs[y]=x
    assert sorted(arcs)==H
    for i,j in enumerate(M):arcs[-1-i]=-1-j
    unused=set(chord)
    out=[None]*(ports-len(M))
    for i in range(len(M),ports):
        x=-1-i
        if x not in unused:continue
        while True:
            unused.remove(x)
            x=chord[x]
            unused.remove(x)
            if x not in arcs:break
            x=arcs[x]
        a,b=i-len(M),-1-x-len(M)
        out[a]=b;out[b]=a
    if right:
        if unused:return None
        assert None not in out
        return tuple(out)
    x=next(iter(unused))
    while x in unused:
        unused.remove(x)
        unused.remove(chord[x])
        x=arcs[chord[x]]
    return None if unused else ()

def good(n,L,U):
    M=trace(n,[],L,())
    return M and trace(n,L,U,M)==M and trace(n,L,[],M)==()

exceptions={(0,2,0),(0,2,1),(0,3,0),(1,2,0),(2,2,0),(1,2,1),(2,2,1)}
def verify_families(limit=8,cap=12):
    # Coordinates are j-2 and u.
    rays=sorted([(a,b) for a in range(limit+1) for b in range(limit+1) if gcd(a,b)==1],
                key=lambda v:Fraction(v[1],sum(v)))
    for kind in range(3):
        ct=Counter()
        bad=set()
        for (a,b),(c,d) in zip(rays,rays[1:]):
            assert a*d-b*c==1
            for x in range(cap+1):
                for y in range(cap+1):
                    j,u=2+x*a+y*c,x*b+y*d
                    base=parameters(kind,j,u)
                    plus=[]
                    if x==cap:plus.append(parameters(kind,j+a,u+b))
                    if y==cap:plus.append(parameters(kind,j+c,u+d))
                    if (kind,j,u) in exceptions:
                        assert not plus
                        continue
                    for i,_ in enumerate(options(*base)):
                        B=data(base,i)
                        if stable(B,[data(q,i) for q in plus]) and good(*B):
                            ct[len(plus)]+=1
                            break
                    else:bad.add((j,u,tuple(plus)))
        print('kind',kind,'domains',sorted(ct.items()),'bad',len(bad),sorted(bad)[:5])
        assert not bad
if __name__=='__main__':
    verify_families()
    import small
    small.verify()
