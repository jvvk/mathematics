from flint import arb as R,ctx
from math import factorial as fact
from fractions import Fraction
from functools import cache
ctx.prec=110
pi=R.pi()
M,K=512,1024
def selberg(a,b,u,v):
    # ordered Dirichlet recursion
    A,B=1+7*u,1+7*v
    S=Fraction(4**(a+8*a*(a-1)//2+7*((u+v)*a+u*v)),fact(b)**7)
    for k in range(a,0,-1):
        S*=Fraction(fact(4*k-1)*fact(A-1)*fact(B-1),6*fact(A+B+4*(k-1)-1))
        A+=4
        B+=4
    return S

def cap(n,a,b,i):
    z=4*(M*M-i*i)
    d=(n-2)*i*i
    if z>=d:return R(0)
    if not z:return R(1)
    return ((1-R(z)/d).beta_lower((a-1)/2,0.5,regularized=True)*b/2).min(1)

@cache
def radial(n,a,b):
    # C_n/C_{n-1} times the beta integral
    A=R(2)**((n-1)/2)*R((a+1)/2).gamma()*R((b+1)/2).gamma()/(2*pi.sqrt()*R(n/2).gamma())
    total=R(0)
    def row(i):
        for j in range(3*K+1):
            t=1+R(j)*(j+4*i)/(K*K)
            yield t,t.sqrt()**(-b-1),R(4)/5*(2/(1+t)).sqrt()**n
    high=list(row(0))
    for i in range(M):
        low,high=high,list(row(i+1))
        z=1-(R(i)/M)**2
        pref=A*z.sqrt()
        values=[]
        for (l,p,q),(r,P,Q) in zip(low,high[1:]):
            values.append((pref*p-q).max(pref*P-Q)+q*n*(n+2)/32*((r-l)/(1+l))**2)
        def bound(shift):
            best=pref*R(10).sqrt()**(-b-1)
            S=R(0)
            V=shift**b
            for j,x in enumerate(values,1):
                prev,V=V,(j*n+shift)**b
                S+=x*(V-prev)
                best=best.max(S/V)
            return best.root(6)**7
        f,h=bound(2*i*n),bound(4*i)
        p=cap(n,a,b,i+1)
        term=(1-p)*f+p*f.max(h)
        total+=term*z.root(12)**(7*n-6*a-12)*((i+1)**a-i**a)
    return total/M**a

if __name__=='__main__':
    for n in range(18,22):
        U=R(0)
        for s in range(2):
            a=(n-s)//2
            b=n-1-a
            S=selberg(a,b,s,b+1-a-s)
            C=pi.sqrt()**a/R(1+a/2).gamma()
            if a>b:C*=R(2).sqrt()
            U+=((R(S.numerator)/S.denominator)*(C*radial(n,a,b))**6).root(7)
        scaled=U*10**18/2**(n//2)
        print(n,scaled,scaled.upper().ceil().unique_fmpz(),flush=True)
