from experiment import *
from scipy.integrate import quad
M=4096
k=np.arange(math.isqrt(40*M))
r=f(k)
err=worst=0
tests=0
for q in range(1,26):
    for a in units(q):
        for t in (0,1,-1,10,-10,40):
            z=(1-1j*t)/M
            direct=sum(np.exp(-z*r)*e((a*r%q)/q))
            u=sqrt(pi/8)/q/np.sqrt(z)
            radius=math.ceil(4*q*abs(z)*sqrt(M))
            dual=u*np.exp(z/2)*sum(H(a,q,h)*e(h/(2*q))*np.exp(-pi*pi*h*h/(2*q*q*z)) for h in range(-radius,radius+1))
            err=max(err,abs(direct-dual))
            worst=max(worst,abs(direct-u*H(a,q))**2/(q*M*abs(z)))
            tests+=1
assert tests==1200 and err<2.41e-14,(tests,err)
print('theta count, max absolute discrepancy, max ratio in (9)',tests,err,worst)
P=M/math.ceil(sqrt(M*log(M)))
for m in [2049,3001,4093]:
    V=B=C=0
    for j in range(1+int(math.log2(P))):
        D=P/2**j
        w=2*2**j
        a=sum(coeff(q,m) for q in range(int(D/2)+1,int(D)+1))
        B+=a
        integral=2*sqrt(M)*quad(lambda x: ((1-2j*pi*x)**(-1.5)*e(-m*x/M)).real,0,w,epsabs=1e-13,epsrel=1e-13)[0]
        V+=a*integral*sqrt(pi/8)*math.exp(m/M)
        C+=sum(coeff(q,m)*(1-q/P) for q in range(int(D/2)+1,int(D)+1))
    L=lam(m+1)
    R=sum(L[m-r[r<m]])
    print('m, R, V by quadrature, extended, tapered',m,R,V,B*sqrt(m/2),C*sqrt(m/2))
    n=2*m+1
    primes=[int(p) for p in np.flatnonzero(lam(200000)) if p>2 and all(p%d for d in range(2,math.isqrt(p)+1))]
    product=math.prod(1-sym(n,p)/(p-1) for p in primes)
    # L via one period and digamma (sum chi = 0)
    from scipy.special import digamma
    a=np.arange(1,4*n+1,2)
    x=(-1.)**((a-1)//2)
    for p in factors(n):
        c=n
        while c%p==0:
            c//=p
            x*=np.array([sym(j,p) for j in a])
    assert sum(x)==0
    L=-sum(x*digamma(a/(4*n)))/(4*n)
    J=math.prod((1-sym(n,p)/(p-1))/(1-sym(n,p)/p) for p in primes)
    assert abs(product-J/L)<1e-3*product,(n,product,J/L)
    print('N, S(<200000), J(<200000)/L(1), L(1)',n,product,J/L,L)
