"""Direct finite Fourier check of (4) term by term for a complex character mod 5."""
from math import gcd, pi
from cmath import exp

def mobius(n):
    sign=1
    for i in range(2,n+1):
        if n%i==0:
            n//=i
            if n%i==0:
                return 0
            sign=-sign
    return sign

def lam(s,N):
    v=1
    for p in range(2,s+1):
        if s%p==0:
            s//=p
            if p==2: v*=-1
            elif N%p==0: return 0
            else: v*=1 if pow(N,(p-1)//2,p)==1 else -1
    return v

def psi(x):
    return (0,1,1j,-1j,-1)[x%5]
def poly(k):
    return 2*k*(k+1)

tested=0
for s in range(1,41):
    q=5*s
    e=[exp(2j*pi*a/q) for a in range(q)]
    units=[a for a in range(q) if gcd(a,q)==1]
    gauss=sum(psi(a).conjugate()*e[a] for a in units)
    data=[(a,psi(a)*sum(e[a*poly(k)%q] for k in range(q))) for a in units]
    for n in range(1,4*q+1,4):
        direct=gauss*sum(c*e[-a*n%q] for a,c in data)/(q*len(units))
        factored=0
        if gcd(5,s)==1 and mobius(s):
            D=sum(psi(n-poly(k)).conjugate() for k in range(5))/4
            phi=sum(gcd(i,s)==1 for i in range(s))
            factored=D*mobius(s)*lam(s,2*n+1)/phi
        assert abs(direct-factored)<1e-10
        tested+=1
assert tested==4100,tested
print(tested,'complex coefficient comparisons passed, tolerance 1e-10')
