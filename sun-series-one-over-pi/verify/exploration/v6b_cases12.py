"""V6b: cases 1,2 with Sun's n-ordered sums (absolutely convergent); compare g with m0 DR/(w LX) and the final value."""
exec(open('v6_numeric.py').read().split("rng=")[0])
from math import comb
def Fn(n,x): return sum(comb(n,k)*comb(n+2*k,2*k)*comb(2*k,k)*x**(n-k) for k in range(n+1))
def sums(x,t,N):
    g=mpf(0); h=mpf(0); tt=mpf(t)
    for n in range(N):
        term=comb(2*n,n)*Fn(n,x)*tt**n; g+=term; h+=n*term
    return g,h
from mpmath import mpf
for c,(x,t,N) in {1:(-324,mpf(-1)/1728,1500),2:(-20,mpf(-1)/160,700)}.items():
    d=cases[c]; M=d['M']; t0=d['tau']; z0=d['z0']
    g,h=sums(x,t,N)
    w0=sqrt(d['w2'](z0)); LX=z0*diff(d['X'],z0)
    print('case',c,' g =',mp.nstr(g,25),'  m0 DR/(w LX) =',mp.nstr((d['m0']*DR(M,t0)/(w0*LX)).real,25))
    a,b=d['ab']; print('        alpha h+beta g =',mp.nstr(a*h+b*g,25),' Sun RHS =',mp.nstr(d['rhs'],25))
