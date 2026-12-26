from flint import acb,arb,ctx
from math import comb
from functools import cache
ctx.prec=126
@cache
def base(power,f,even,k):
    def integrand(z,analytic):
        g=1+z*z
        if even:
            g+=z/10
            mult=1+z
        else:
            mult=((5+4j*z)/(5-4j*z))**f
        return z**k*mult/g.sqrt(analytic=analytic)**power
    return acb.integral(integrand,-1,1)
def scalar(n,f,h,j,k):
    even=(j%2==0)
    if even:f=0
    a=(j-1)//2
    t=sum((-1)**i*comb(a,i)*base(n+2*h,f,even,k+2*i) for i in range(a+1))
    if not even and k%2:
        assert t.real.contains(0)
        return t.imag
    assert t.imag.contains(0)
    return t.real
if __name__=='__main__':
    with open("integrals.txt","w") as out:
        for n in range(18,22):
            for h in range(4):
                for j in range(1,n):
                    for k in range(2*h+1):
                        for f in range(5 if j%2 else 1):
                            y=scalar(n,f,h,j,k)*10**27
                            l=int(y.lower().floor().unique_fmpz())
                            r=int(y.upper().ceil().unique_fmpz())
                            assert 0<=r-l<=2
                            print(n,h,j,k,f,l,r,file=out)
    print(base.cache_info())
