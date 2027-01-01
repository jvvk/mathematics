from fractions import Fraction as F
from math import gcd
from collections import Counter

# Counting and equidistribution behind the dyadic factors
for j in range(2,14):
    q=2**j
    c=Counter((1-2*k*(k+1))%q for k in range(q))
    assert c=={i:4 for i in range(1,q,4)}
print('2-adic fibers OK through 8192')
# Principal Ramanujan coefficient, scaled by q*phi(q)
for q in range(1,151):
    def mu(n):
        z=1
        for p in range(2,n+1):
            if n%p==0:
                n//=p
                z=-z
                if n%p==0:return 0
        return z
    if not mu(q):continue  # squarefree moduli only
    def jac(n,q):
        v=1
        for p in range(3,q+1,2):
            if q%p==0:
                q//=p
                v*=0 if n%p==0 else (1 if pow(n,(p-1)//2,p)==1 else -1)
        return v
    ram=[sum(d*mu(q//d) for d in range(1,q+1) if gcd(y,q)%d==0) for y in range(q)]
    for n in range(1,4*q+1,4):
        assert sum(ram[(2*k*(k+1)-n)%q] for k in range(q))==q*(jac(2*n+1,q) if q%2 else -1*jac(2*n+1,q//2))
print('principal local sums OK through 150 (before mu, even q has minus at 2)')
D=F(100,399)
print('saving',D,'exception exponent',1-D,'U lower',F('3.156342')/F('3.99'))
assert F('3.156342')*D>F('.79') and F('4.22')/5>F('.79') and F('.252')>F(1,5)
print('minimum mean square savings by endpoint tests')
expected=[F('63/250'),F('2627/9000'),F('2627/9000'),F('23/50'),F('9/20'),F('9/20')]
found=[]
for u,p in [(F('.79'),F('.47')),(F(1),F('.45'))]:
    for l,r,a,k in [(F(0),F('.225'),lambda t:4*t,F('.252') if u<1 else F('.30')),(F('.225'),F('.35'),lambda t:40*t/9,0),(F('.35'),F('.5'),lambda t:6*t/(1+t),0)]:
        if u==1 and l==0:l=F('.20')
        m=min(2*u*t-max(k*(a(t)-1),p*(a(t)-1)) for t in (l,r))
        found.append(m)
        print(u,p,l,r,m)
assert found==expected,found
assert F('.48')+F('.515')<1
print("repulsion plus density",F(".48")+F(".515"))
