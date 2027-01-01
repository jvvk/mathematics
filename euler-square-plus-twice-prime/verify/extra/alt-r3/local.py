"""Independent check of (4), C_psi as conditional mean, and local properties 1-3, for many conductors."""
from math import gcd, pi, sqrt
from cmath import exp
import itertools
def e(x): return exp(2j*pi*x)
def F(k): return 2*k*(k+1)
def factor(n):
    f={};p=2
    while p*p<=n:
        while n%p==0: f[p]=f.get(p,0)+1; n//=p
        p+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
def mu(n):
    f=factor(n)
    return 0 if any(v>1 for v in f.values()) else (-1)**len(f)
def phi(n):
    r=n
    for p in factor(n): r=r//p*(p-1)
    return r
def legendre(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1
def lam(s,N):
    v=1
    for p,j in factor(s).items():
        if j>1: return 0
        v*= -1 if p==2 else legendre(N,p)
    return v
def characters(r):
    """all Dirichlet characters mod r as dicts, by brute-force group generation"""
    units=[a for a in range(r) if gcd(a,r)==1]
    # find generators greedily with orders
    gens=[];sub={1%r}
    for g in units:
        if g in sub: continue
        # order of g relative to sub
        k=1;x=g
        while x not in sub: x=x*g%r;k+=1
        gens.append((g,k,x))  # g^k = x in sub
        sub={(a*pow(g,i,r))%r for a in sub for i in range(k)}
    # build characters recursively: chi defined on sub; extend
    chars=[{1%r:1+0j}]
    cur={1%r}
    for g,k,x in gens:
        new=[]
        for ch in chars:
            target=ch[x]
            import cmath
            base=cmath.exp(cmath.log(target)/k)
            for j in range(k):
                val=base*e(j/k)
                d={}
                for a in cur:
                    for i in range(k):
                        d[a*pow(g,i,r)%r]=ch[a]*val**i
                new.append(d)
        chars=new
        cur={(a*pow(g,i,r))%r for a in cur for i in range(k)}
    return chars
def is_primitive(ch,r):
    for p in factor(r):
        d=r//p
        if all(abs(ch[a]-1)<1e-9 for a in ch if a%d==1%d): return False
    return True
def val(ch,r,x):
    return ch.get(x%r,0)
tested=0;maxerr=0
props=[]
for r in [1,3,4,5,7,8,9,12,15,16,20,21,25,27,28,35,36,45]:
    chs=[c for c in characters(r) if is_primitive(c,r)] if r>1 else [{0:1+0j}]
    assert len(characters(r))==phi(r) if r>1 else True
    for ch in chs:
        psi=(lambda x,ch=ch,r=r: 1 if r==1 else val(ch,r,x))
        for s in [1,2,3,5,6,7,10,11,15,4,9,14]:
            q=r*s
            if q>230: continue
            units=[a for a in range(q) if gcd(a,q)==1]
            chi=lambda a: psi(a) if gcd(a,q)==1 else 0
            taubar=sum(chi(c).conjugate()*e(c/q) for c in units)
            g={a:sum(e(a*F(k)/q) for k in range(q))/q for a in units}
            for n in range(1,4*q+1,4):
                N=2*n+1
                direct=sum(g[a]*e(-a*n/q)*chi(a) for a in units)*taubar/phi(q)
                D=sum(psi(n-F(k)).conjugate() if gcd(n-F(k),r)==1 else 0 for k in range(r))/phi(r)
                fac=D*mu(s)*lam(s,N)/phi(s) if gcd(s,r)==1 else 0
                err=abs(direct-fac);maxerr=max(maxerr,err);tested+=1
                assert err<1e-8,(r,s,n,direct,fac)
        # local properties
        for n in range(1,4*r*3+1,4):
            N=2*n+1
            allowed=[k for k in range(r) if gcd(n-F(k),r)==1]
            D=sum(psi(n-F(k)).conjugate() for k in allowed)/phi(r)
            sig=1
            for p in factor(r): sig*= (1-(-1 if p==2 else legendre(N,p))/(p-1))
            C=D/sig
            Cdirect=sum(psi(n-F(k)).conjugate() for k in allowed)/len(allowed)
            assert abs(C-Cdirect)<1e-9 and abs(C)<=1+1e-9
            # predicted: zero unless structure; bound
            f=factor(r)
            pred_zero=False;bound=1.0
            for p,j in f.items():
                if p==2:
                    if j>=3: pred_zero=True
                elif N%p==0:
                    if j>=2: pred_zero=True
                else:
                    bound*=min(1,p**(-j/2)*p/(p-2)) if p>2 else 1
            if pred_zero: assert abs(C)<1e-9,(r,n,C)
            assert abs(C)<=bound+1e-9,(r,n,C,bound)
            # expectation mod a multiple
            for mult in (2,3,5):
                q0=r*mult
                al=[k for k in range(q0) if gcd(n-F(k),q0)==1]
                C2=sum(psi(n-F(k)).conjugate() for k in al)/len(al)
                assert abs(C2-C)<1e-9
print('coefficient comparisons',tested,'max err',maxerr)
print('local properties OK')
