from independent import *
import certify as author
from itertools import permutations,combinations
from math import pi,atan,sqrt,prod

def differences(poly,i,j,k):
    # multiply by (x_j - x_i)^k, with variable a standing for 4
    out=Counter()
    for exp,c in poly.items():
        for l in range(k+1):
            e=list(exp)
            e[i]+=l
            e[j]+=k-l
            out[tuple(e)]+=c*comb(k,l)*(-1)**l
    return {e:c for e,c in out.items() if c}

def direct(a,b,s,p):
    # nodes translated to (0,4). Directly expand Delta(y)*Delta(Y)^p
    poly={(0,)*(a+1):1}
    for i,j in combinations(range(a),2):
        poly=differences(poly,i,j,p+1)
    if b+1-a-s:
        for i in range(a):
            poly=differences(poly,i,a,p)
    total=F()
    for e,c in poly.items():
        deno=1
        power=0
        for i in range(a):
            power+=e[i]+1+s*p
            deno*=power
        total+=F(c*4**(power+e[a]+s*(b+1-a-s)*p),deno)
    return total/fac(b)**p

def gap_check(Y):
    # integrate the determinant Delta(w) over independent gaps by rows
    b=len(Y)-1
    rows=[[F(y**k-x**k,k) for k in range(1,b+1)] for x,y in zip(Y,Y[1:])]
    d=sum((-1)**sum(x>y for x,y in combinations(perm,2))*prod(rows[i][k] for i,k in enumerate(perm)) for perm in permutations(range(b)))
    assert d==F(prod(y-x for x,y in combinations(Y,2)),fac(b))

ng=0
for b in range(6):
    for Y in combinations([F(k,2) for k in range(-4,5)],b+1):
        gap_check(Y)
        ng+=1
print('gap checks',ng)
ns=0
for a in range(4):
    for u,v in product((0,1),repeat=2):
        b=a+u+v-1
        if b<0: continue
        row=[]
        for p in (1,2,3,5,7):
            value=direct(a,b,u,p)
            assert value==sel(a,b,u,p)
            row.append(str(value))
            ns+=1
        if a==2: print('a,b,u,v',a,b,u,v,'p=1,2,3,5,7:',*row)
print('moment checks',ns)
print('q2',atan(sqrt(2))/pi)

# Exact checks of the Schur map, projection signs and norms on a rational grid.
# Work with integer coefficients carrying the common denominator 2^m.
def schur(V):
    W=V+[0]
    for t in [-2,-1,0,1,2]:
        B=[2*x+t*y for x,y in zip(W,W[::-1])]
        if abs(t)==2:
            assert B==[t//2*y for y in B[::-1]]
            assert abs(B[-1])==B[0]
        else:
            assert [2*x-t*y for x,y in zip(B,B[::-1])]==[(4-t*t)*x for x in W]
            yield B
def proj(V):
    W=V+[0]
    P=[x+y for x,y in zip(W,W[::-1])]
    N=[x-y for x,y in zip(W,W[::-1])]
    assert sum(x*x for x in P+N)==4*sum(x*x for x in V)
    assert sum(P)>0 and sum(N)==0
    assert sum((-1)**i*y for i,y in enumerate(P if len(V)%2 else N))==0
    assert sum((x-y)**2 for x,y in zip(P,N))==4*sum(x*x for x in V)
    for t in (-2,-1,0,1,2):
        assert 4*sum((2*x+t*y)**2 for x,y in zip(W,W[::-1]))==sum((2+t)**2*x*x for x in P)+sum((2-t)**2*x*x for x in N)
V=[[1]]
count=0
for m in range(8):
    for v in V: proj(v)
    count+=len(V)
    V=[b for v in V for b in schur(v)]
print('projection tests',count,'Schur tests',5*count)

lo=F(314159,100000)
assert 6**3*3**3*2**2*2**7<5**5*lo**6
assert 256/(24*lo**3)*F(3,7)**3*F(4,7)**4<F(8,9)**49
print('Machin, Theorem 4(b)/(c) inequalities R(2,5/12) < 2^(-7/24) and R(7,1)^14 < (8/9)^49 OK')
print('R7, R2, threshold', (256/(24*pi**3))**(1/14)*(3/7)**(3/14)*(4/7)**(2/7),(sqrt(6)/pi)**.25*(3/5)**.125*(2/5)**(1/12),2**(-7/24))
gmin=F(399,400)-F(65,1024)-F(1,320)
bound=F(33,32)**6*(1+F(65,1024))**7*(1+F(33,32))*F(100,93)**12
assert gmin>F(93,100) and bound<32
print('g lower, modulus upper, Simpson error',float(gmin),float(bound),float(F(2*24*32**5,180*8192**4)))

# Containment for nontrivial weights, equality for exact zero intervals
nw=0
for n in range(3,18):
    for h in range(2 if n<16 else 4):
        A=author.weights(n,h,True)|author.weights(n,h,False)
        assert len(A)==(n-1)*(2*h+1)
        for j in range(1,n):
            for k,(l,r) in enumerate(weights(n,h,j)):
                x,y=A[j,k]
                assert F(x,author.D)<=F(l,D)<=F(r,D)<=F(y,author.D)
                nw+=1
print('W intervals contained',nw)
cert=[list(map(int,line.split())) for line in open('../../deg3-17/certificate.txt').readlines()[1:]]
assert [r[0] for r in cert]==list(range(3,18))
assert all(9*l>=40*u for _,l,u,_ in cert)   # floor(10^9 L), ceil(10^9 U): sufficient for 40U <= 9L
print('certificate rows with 40U <= 9L (scaled)',len(cert),'max ratio bound',max(r[3] for r in cert))

# Numerical tests of the moment formula S_p of Lemma 8.1 with fractional p, and residuals in the
# expansion of log S_p in Lemma 8.2.
import mpmath as mp
mp.mp.dps=45
def logS(a,u,v,p):
    z=(p+1)/mp.mpf(2)
    b=a+u+v-1
    logG=mp.loggamma
    return ((a+z*a*(a-1)+p*(u+v)*a+p*u*v)*mp.log(4)-logG(a+1)-p*logG(b+1)
            +mp.fsum(logG(1+p*u+j*z)+logG(1+p*v+j*z)+logG(1+(j+1)*z)
            -logG(2+p*(u+v)+(a+j-1)*z)-logG(1+z) for j in range(a)))
# a=2 both endpoints: directly integrate using expansion of (1-x)^p?
# Instead use a=1 both endpoints, a=2 no endpoints, and a=2 one endpoint
# (substitute x=y*r in the ordered integral).
errs=[]
for p in [mp.mpf('1.000001'),mp.mpf('1.5'),mp.mpf('7.25')]:
    vals=[(1,1,1,mp.quad(lambda x:(2*x*(4-x))**p,[0,4])),
          (2,0,0,mp.quad(lambda t:(4-t)*t**(p+1),[0,4])),
          (2,1,0,4**(3*p+3)/(3*p+3)*mp.quad(lambda x:x**p*(1-x)**(p+1),[0,1])/2**p)]
    errs.extend(abs(mp.exp(logS(a,u,v,p))/val-1) for a,u,v,val in vals)
print('fractional moments',len(errs),'max relative error',mp.nstr(max(errs),3))
assert max(errs)<mp.mpf('1e-40')
for a in (8,64,512):
    rem=[]
    for p in (mp.mpf('1.000001'),2,5,7):
        z=(p+1)/mp.mpf(2)
        K=(z*mp.log(z)+(1-z)*mp.log(mp.pi)-mp.loggamma(1+z))/p
        for u,v in product(range(2),repeat=2):
            logC=a/2*mp.log(mp.pi)-mp.loggamma(1+a/2)+(1-u)*(1-v)*mp.log(2)/2
            rem.append(abs(logS(a,u,v,p)-(p+1)*logC-a*p*K)/mp.log(a))
    print('a',a,'max abs residual of the Lemma 8.2 expansion of log S_p / log(a)',mp.nstr(max(rem),7))
