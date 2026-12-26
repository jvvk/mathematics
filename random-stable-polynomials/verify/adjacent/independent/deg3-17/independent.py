"""Independent rational bounds for Theorem 4(a), degrees 3-17: the lower bound L for q_(n-1)/c_(n-1)
and the upper bound U for the excess (Section 8). No imports from certify.py."""
from math import factorial as fac, comb, lcm, isqrt
from fractions import Fraction as F
from functools import cache
from itertools import product
from collections import Counter

def pi_bounds():
    def atan(d,k):
        return sum(F((-1)**i,(2*i+1)*d**(2*i+1)) for i in range(k))
    lo = 16*atan(5,6)-4*atan(239,7)
    hi = 16*atan(5,7)-4*atan(239,6)
    assert F(314159,100000)<lo<hi<F(314160,100000)
    return lo,hi

P,Q = pi_bounds()
D = 10**24
M = 8192
def up(x,k):
    # Integer Newton from above, then verify endpoints
    N = (x.numerator*D**k)//x.denominator
    r = 1 << ((N.bit_length()+k-1)//k)
    while r**k>N:
        r = ((k-1)*r+N//r**(k-1))//k
    assert r**k <= N < (r+1)**k
    return F(r+1,D)

def G(j,pi): # Gamma(j/2)^2 by duplication
    r=j//2
    return (F(fac(2*r),4**r*fac(r))**2*pi if j%2 else F(fac(r-1)**2))

def sel(a,b,s,p):
    # ordered integral by recursion, G returns squared gamma
    v=b+1-a-s
    A,B,z=2+2*p*s,2+2*p*v,p+1
    t=F(4**(a+z*a*(a-1)//2+p*a*(s+v)+p*s*v),fac(b)**p)**2
    for k in range(a,0,-1):
        t *= G(k*z,P)*G(A,P)*G(B,P)/(G(z,P)*G(A+B+(k-1)*z,P))
        A+=z
        B+=z
    root=F(isqrt(t.numerator),isqrt(t.denominator))
    assert root**2==t
    return root

def sphere(n,a,b,A2):
    # scale slopes and intercepts by D and round outwards
    U=[isqrt((D**2*A2.numerator*i**(b+1))//(A2.denominator*M**(b+1)))+1 for i in range(1,M+1)]
    V=[isqrt((9*D**2*(2*i)**n)//(16*(M+i)**n))*D for i in range(M)]
    assert U==sorted(U)
    e=5*n-4*a-8
    assert e>=0
    def rows(l,r,start,stop):
        if l>=r: return 0
        i=(l+r)//2
        z=M*M-i*i
        x=isqrt((D*D*z)//(M*M))+1
        # For smaller i, x increases so the last maximizing column can only increase.
        y,j=max((x*U[k]-V[k],k) for k in range(start,stop))
        assert y>=0
        val=isqrt(isqrt(isqrt((z**e*y**10)//(M**(2*e)*D**12))))+1
        return (val*((i+1)**a-i**a)+rows(l,i,j,stop)+rows(i+1,r,start,j+1))
    return F(rows(0,M,0,M),D*M**a)

def excess(n):
    a,b=n//2,(n-1)//2
    A2=2**(n-3)*G(a+1,Q)*G(b+1,Q)/(P*G(n,P))
    bound=0
    for s in range(2):
        C2=Q**a/G(a+2,P)*(2 if a>b else 1)
        I=sphere(n,a,b,A2)
        bound+=up(sel(a,b,s,5)*C2**2*I**4,5)
        a,b=b,a
    return bound/2**(n//2)

# g = (5/4)^2 (1 - Y/125), Y = 45-80 t^2 - [even] 8 t.
# abs(Y/125) < 37/100. Expand (1-Y/125)^(-power/2) to terms 0..99.
K=100
tail=comb(11+K,K)*F(37,100)**K/(1-F(37,100)*F(K+12,K+1))
assert 4*tail < F(1,D)
T=2*7+1+6
den=lcm(*range(1,2*K+T+2))
@cache
def integrals(even):
    # row[k][i] = den * integral t^i Y^k
    v=[0 if i%2 else 2*den//(i+1) for i in range(2*K+T+1)]
    ans=[]
    for k in range(K):
        ans.append(v[:T+1])
        v=[45*x-8*even*y-80*z for x,y,z in zip(v,v[1:],v[2:])]
    return ans

@cache
def powers(power,even):
    assert power<=24
    coef=F(4,5)**power/den
    values=[F(0)]*(T+1)
    for k,row in enumerate(integrals(even)):
        values=[x+coef*y for x,y in zip(values,row)]
        coef*=F(power+2*k,250*(k+1))
    return values

def weights(n,h,j):
    e=int(j%2==0)
    v=powers(n+2*h,e)
    l=(j-1)//2
    W=[]
    for k in range(2*h+1):
        x=sum((-1)**i*comb(l,i)*(v[k+2*i]+e*v[k+2*i+1]) for i in range(l+1))
        r=(D*x)//1
        W.append((0,0) if not e and k%2 else (r-1,r+2))
    return W

def mu(n,h):
    # Pull polynomial back from degree n-1 to 0. Carry exact denominators D^steps.
    poly=Counter(tuple(sorted(idx*2)) for idx in product(range(n),repeat=h))
    poly={idx:(c,c) for idx,c in poly.items()}
    for j in range(n-1,0,-1):
        W=weights(n,h,j)
        nxt={}
        for idx,(lo,hi) in poly.items():
            # 0 forces unreflected, j forces reflected; retain multiplicity
            k0=idx.count(j)
            inner=[i for i in idx if 0<i<j]
            zeros=(0,)*(len(idx)-len(inner))
            for bits in product((0,1),repeat=len(inner)):
                a,b=W[k0+sum(bits)]
                if a==b==0: continue
                key=zeros+tuple(sorted(j-i if flag else i for i,flag in zip(inner,bits)))
                u,v=nxt.get(key,(0,0))
                vals=(a*lo,a*hi,b*lo,b*hi)
                nxt[key]=(u+min(vals),v+max(vals))
        poly=nxt
    assert list(poly)==[(0,)*(2*h)]
    return tuple(F(x,D**(n-1)) for x in next(iter(poly.values())))

def lower(n):
    nodes=[F(1)] if n<16 else [F(49,50),F(5,3)]
    d=2*len(nodes)
    # Solve interpolation equations directly
    rows=[]
    for r in nodes:
        rows.append([r**(2*i) for i in range(d)]+[r**(-n)])
        rows.append([2*i*r**(2*i) for i in range(d)]+[-n*r**(-n)])
    for i in range(d):
        rows[i]=[x/rows[i][i] for x in rows[i]]
        for j in range(d):
            if j!=i: rows[j]=[x-rows[j][i]*y for x,y in zip(rows[j],rows[i])]
    return sum(min(row[-1]*x for x in mu(n,h)) for h,row in enumerate(rows))

if __name__=='__main__':
    print('n floor(1e9 L) ceil(1e9 U) ceil(1000 bound)')
    for n in range(3,18):
        L,U=lower(n),excess(n)
        assert L>4*U>0 and 40*U<=9*L
        print(n,L*10**9//1,-((-U*10**9)//1),750-((-1000*U/L)//1),flush=True)
