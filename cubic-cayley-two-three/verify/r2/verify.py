"""Standalone positive certificates for round2.md. Run with python3 -B verify.py."""
import json
from collections import Counter
from itertools import permutations
from pathlib import Path
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')


def mul(x,y):
    if len(x)==5:
        return tuple(x[i] for i in y)
    a,b,c,d=x
    u,v,w,t=y
    return ((a*u+b*w)%5,(a*v+b*t)%5,(c*u+d*w)%5,(c*v+d*t)%5)

def inverse(x):
    if len(x)==5:
        return tuple(x.index(i) for i in range(5))
    a,b,c,d=x
    return (d,-b%5,-c%5,a)

def enum(e,T):
    L=[e]
    S={e}
    for g in L:
        for t in T:
            v=mul(g,t)
            if v not in S:
                L.append(v)
                S.add(v)
    return L

def order(x,e):
    y=x
    for i in range(1,121):
        if y==e:return i
        y=mul(y,x)
    raise ValueError

def eligible(L):
    e=L[0]
    orders={x:order(x,e) for x in L}
    return {(x,y) for x in L for y in L
            if orders[x]==orders[y]==orders[mul(y,inverse(x))]
            and len(enum(e,[x,y]))==len(L)}

def group_checks():
    e=tuple(range(5))
    a=(1,0,3,2,4)
    b=(0,2,4,3,1)
    T=[mul(mul(t,a),t) for t in (e,b,mul(b,b))]
    L=enum(e,T)
    assert len(L)==60 # T consists of even permutations
    u,v=[mul(t,a) for t in T[1:]]
    S=list(permutations(e))
    orb={(mul(mul(g,u),inverse(g)),mul(mul(g,v),inverse(g))) for g in S}
    assert len(orb)==120 and eligible(L)==orb
    print('A5',len(L),'eligible',len(orb),'orders',sorted({order(x,e) for x,y in orb}))
    E=(1,0,0,1)
    U,V=(4,4,0,4),(4,0,1,4)
    B=enum(E,[U,V])
    assert len(B)==120 and all((i*l-j*k)%5==1 for i,j,k,l in B)
    # Simultaneous traversal constructs and checks a projection.
    pi={E:e}
    for x in B:
        for g,h in [(U,u),(V,v)]:
            y=mul(x,g)
            assert pi.setdefault(y,mul(pi[x],h))==mul(pi[x],h)
    assert set(pi.values())==set(L)
    assert {x for x in B if pi[x]==e}=={E,(4,0,0,4)}
    assert all(pi[mul(x,y)]==mul(pi[x],pi[y]) for x in B for y in B)
    comm={mul(mul(x,y),inverse(mul(y,x))) for x in B for y in B}
    assert len(enum(E,comm))==120
    pairs=eligible(B)
    assert (U,V) in pairs and len(pairs)==120
    assert {(pi[x],pi[y]) for x,y in pairs}==orb
    print('SL2(5)',len(B),'eligible',len(pairs),'orders',sorted({order(x,E) for x,y in pairs}))
    return [(L,T),(B,[E,U,V])]

def polygon(L,T,P):
    n=2*len(L)
    # Undirected adjacency, oriented increments in the free abelian group.
    D=[{} for i in range(n)]
    for i,g in enumerate(L):
        for t,(x,y) in zip(T,[(0,0),(1,0),(0,1)]):
            u,v=2*i,2*L.index(mul(g,t))+1
            D[u][v]=(x,y)
            D[v][u]=(-x,-y)
    assert sorted(P)==list(range(n)) and P[0]==0
    H=[(0,0)]
    for u,v in zip(P,P[1:]+P[:1]):
        x,y=D[u][v]
        a,b=H[-1]
        H.append((a+x,b+y))
    z=H[-1]
    d=(0,-z[0])
    assert z==((1,-1) if n==120 else (-1,0))
    assert d[0]*z[1]-d[1]*z[0]==1
    C=[]
    for i,u in enumerate(P):
        v,=set(D[u])-{P[i-1],P[(i+1)%n]}
        j=P.index(v)
        x=H[i][0]+D[u][v][0]-H[j][0]
        y=H[i][1]+D[u][v][1]-H[j][1]
        r=x*z[1]-y*z[0]
        t=d[0]*y-d[1]*x
        assert (x,y)==(r*d[0]+t*z[0],r*d[1]+t*z[1])
        C.append((j,r,t))
    for i,(j,r,t) in enumerate(C):
        assert C[j]==(i,-r,-t)
    print('polygon',n,'z',z,'d',d)
    return C

def specs():
    for k in range(4,14):yield ('tile',k,7,0)
    for w in (2,3):
        yield ('fold',2*w,8,w)
        for s in range(-7,8):yield ('roll',w,14,s)
    for m in range(2,14):
        for w in range(2,m+1 if m<7 else 4):
            for s in range(m):yield ('full',w,m,s)

def edits(C,key,p):
    mode,k,h,s=key
    n=len(C)
    assert p and len(set(p))==len(p)
    used=set()
    for x,y in zip(p,p[1:]+p[:1]):
        assert 0<=x<k*h*n and x%2==0
        i,l=divmod(x,h*n)
        t,v=divmod(l,n)
        j,r,b=C[v]
        i+=r
        t+=b
        if mode in ('roll','full'):
            q,i=divmod(i,k)
            t+=q*s
        if mode=='full':t%=h
        assert 0<=i<k and 0<=t<h
        u=(i*h+t)*n+j
        assert u%2==1 and x not in used and u not in used
        used.update((x,u))
        assert y//(h*n)==i
        assert abs(y-u)==1 or (mode=='full' and abs(y-u)==h*n-1)
        yield x,u,y

def circles(w,L):
    return [{i*L+(j-1)%L,i*L+(j+1)%L} for i in range(w) for j in range(L)]

def apply(G,E,f):
    for x,u,y in E:
        x,u,y=f(x),f(u),f(y)
        G[u].remove(y)
        G[y].remove(u)
        assert u not in G[x] and x!=u
        G[x].add(u)
        G[u].add(x)

def check(G):
    assert all(len(r)==2 for r in G)
    A=[0]
    seen={0}
    for x in A:
        for y in G[x]:
            assert x in G[y]
            if y not in seen:
                A.append(y)
                seen.add(y)
    assert len(A)==len(G)

def finite(C,R):
    n=len(C)
    assert len(R)==len(set(specs())) and set(R)==set(specs())
    for key,p in R.items():
        mode,k,h,s=key
        G=circles(s,2*h*n) if mode=='fold' else circles(k,h*n)
        def number(x):
            if mode!='fold':return x
            i,t=divmod(x,h*n)
            return (2*(i%s)+i//s)*h*n+t
        apply(G,edits(C,key,p),number)
        check(G)
    print('certificates',len(R),dict(Counter(k[0] for k in R)),
          'chords',sum(map(len,R.values())))

if __name__=='__main__':
    assert __debug__
    data=json.loads(Path(__file__).with_name('witness.json').read_text())
    assert len(data)==2
    for (L,T),(P,rows) in zip(group_checks(),data):
        C=polygon(L,T,P)
        R={tuple(r[:4]):r[4] for r in rows}
        assert len(R)==len(rows)
        finite(C,R)

def four_cases():
    e=tuple(range(5))
    a=(1,0,3,2,4)
    b=(0,2,4,3,1)
    W=(Path(__file__).with_name('words.txt')).read_text().splitlines()
    assert len(W)==4
    for line,n,r,t in zip(W,[20,40,60,240],[e,a,e,a],[e,e,b,(1,2,0,3,4)]):
        word=line.split()[2]
        def rotate(g):return mul(g[0],b),mul(g[1],t)
        def rep(g):return min(g,rotate(g),rotate(rotate(g)))
        g=(e,e)
        seen=set()
        for digit in word:
            assert digit in '012' and g not in seen
            seen.add(g)
            for i in range(int(digit)):g=rotate(g)
            g=rep((mul(g[0],a),mul(g[1],r)))
        assert g==(e,e) and len(seen)==n
        print('small',n)

if __name__=='__main__':
    four_cases()
