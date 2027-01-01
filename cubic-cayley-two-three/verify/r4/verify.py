"""Small arithmetic tests and explicit checks of face trees. Standard Python."""
from math import gcd
from explore import D as directions
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')


def vectors(d,r,b,side):
    z=4*r+4
    k=1+4*b
    L,U=(1-z,z),(k,z-2)
    def extra(v):
        return (v[0]+k*(d-1),v[1]-2*(d-1))
    return (extra(L) if side=='L' else L,extra(U) if side=='U' else U,(-1,0))

def good(V,p):
    for i,(x,y) in enumerate(V):
        if gcd(x*x+x*y+y*y,p)!=1:return False
        for u,v in V[:i]:
            if gcd(x*v-y*u,p)!=1:return False
    return True

def pick(p,d):
    for r,b in [(0,0),(0,1),(0,2),(0,3),(1,0)]:
        if b>p//2-1 or r+b and p==3:continue
        for side in 'UL':
            if good(vectors(d,r,b,side),p):return r,b,side
    raise ValueError((p,d))

def geometry(n,c,r,b):
    M=n*c; h=M//2; f=n//2
    T=set()
    for i in range(f):
        a=-i
        T.update((a+j,2*i)for j in range(h))
        a+=-h-1 if 1<=i<=b else h-1
        T.update((a+j,2*i+1)for j in range(h+1))
    T.update((-f+j,n-1)for j in range(h))
    p=(h-1-r,2*r+1)
    P=(M-f-1,n-1) if b<f-1 or b==0 else (0,n-1)
    return T,p,P

def check_tree(n,c,d,t,r,b):
    M=n*c; m=M*d; f=n//2
    T,p,P=geometry(n,c,r,b)
    def red(i,j):
        q,j=divmod(j,n)
        return (i+q*n*t)%m,j
    def nb(s):
        i,j=s
        return {red(i+x,j+y)for x,y in directions}
    allT={red(i+M*k,j):k for k in range(d) for i,j in T}
    assert len(allT)==d*(M*n-1)//2
    base={k for k,v in allT.items() if v==0}
    assert sum(len(nb(s)&base) for s in base)==2*(len(base)-1)
    assert not any(allT[s] for a in base for s in nb(a) if s in allT)
    assert p in base and len(nb(p)&base)==3
    parts=[]
    for q in nb(p)&base:
        S={p,q};st=[q]
        for v in st:
            for w in (nb(v)&base)-S:st.append(w);S.add(w)
        S.remove(p);parts.append(S)
    assert sum(map(len,parts))==len(base)-1==len(set.union(*parts))
    def moments(S):
        return tuple(8*sum(q[i]-p[i] for q in S)%n for i in range(2))
    L=next(s for s in parts if any(j==0 for i,j in s))
    U=next(s for s in parts if any(j==n-1 for i,j in s))
    short=next(s for s in parts if s!=L and s!=U)
    assert tuple(map(moments,(L,U,short)))==tuple((x%n,y%n)for x,y in vectors(1,r,b,'U'))
    if d==1:return
    H=nb(P)&allT.keys()
    shift=(t+c//2)//c
    assert (t+c//2)%c==0 and gcd(d,shift*(shift-1))==1
    assert P not in allT and len(H)==3 and {allT[v]for v in H}=={0,1,shift%d}
    if c==1 and (b<f-1 or b==0):
        assert next(s for s in H if allT[s]==1)[1]==n-1
        assert next(s for s in H if allT[s]==shift%d)[1]==0
        assert tuple((x+4*(P[i]-p[i]))%n for i,x in enumerate(moments(base)))==((1+4*b)%n,(-2)%n)

if __name__=='__main__':
    for p in (3,5,7,13):
        print(p,' '.join(''.join(map(str,pick(p,d))) if p>3 or d==1 else '--' for d in range(p)))
    for p in range(3,1000,2):
        if any(p%i==0 for i in range(2,int(p**.5)+1)):continue
        for d in range(p):
            if p>3 or d==1:pick(p,d)
    print('arithmetic through 997 OK')
    count=0
    for n in range(3,20,2):
        for c,d,t in [(1,1,0),(1,3,2),(1,7,3),(1,7,5),(1,13,4),(3,1,2),(3,7,5),(3,7,17)]:
            for r,b in [(0,0),(0,1),(0,2),(0,3),(1,0)]:
                if r+b and (c!=1 or n<5 or b>=n//2 or r and n<13):continue
                check_tree(n,c,d,t,r,b);count+=1
    print(count,'trees and arm sums OK')

def mixed_choice(n):
    target={1:n+4,3:n+2,5:3*n-2,7:n-2}[n%8]
    e=(target-5)//8
    assert 5+8*e==target and 0<=e<n//2 and gcd(target,n)==1
    return e

if __name__=='__main__':
    for n in range(3,10002,2):
        e=mixed_choice(n)
        if n<=101:check_tree(n,1,1,0,0,e)
    print('mixed arithmetic through 10001, square trees through 101 OK')
