from itertools import combinations_with_replacement,product
from math import comb,factorial,prod
from fractions import Fraction as F
from upper import selberg,cap,M
from caps import cap as polycap
from flint import arb
from exact import root_up,D
# all cache allocations and all possible lists
N=0
for j in range(1,21):
 for k in (0,2,4,6):
    length=comb(j+k,k)
    marks=bytearray(length)
    for t in combinations_with_replacement(range(j+1),k):
        r=sum(comb(v+i,i+1) for i,v in enumerate(t))
        assert not marks[r]
        marks[r]=1
    assert all(marks)
    N+=length
print('distinct cache slots',N)
# All sign and degree mesh cap bounds
N=0
for n in range(18,22):
 for s in (0,1):
    a=(n-s)//2
    b=n-a-1
    for i in range(1,M+1):
        p=cap(n,a,b,i)
        H=polycap(a,n,b,F(i,M))
        assert p<=arb(H.numerator)/H.denominator
        N+=1
print('caps',N)
# Direct integration on 0 < x_1 < ... < x_a < 1
N=0
for a,u,v in product(range(1,4),range(2),range(2)):
    b=a+u+v-1
    P={(7*u,)*a:1}
    for i in range(a):
        for j in range(i+1,a+v):
            power=7 if j==a else 8
            Q={}
            for x,c in P.items():
                for k in range(power+1):
                    y=list(x)
                    y[i]+=k
                    if j<a:y[j]+=power-k
                    y=tuple(y)
                    Q[y]=Q.get(y,0)+c*comb(power,k)*(-1)**k
            P=Q
    T=sum(F(c,prod(sum(t[:k])+k for k in range(1,a+1))) for t,c in P.items())
    assert T*4**(a+8*comb(a,2)+7*(a*(u+v)+u*v))/factorial(b)**7==selberg(a,b,u,v)
    N+=1
print("direct ordered Selberg integrals",N)
# Signed step functions, including shifts of zero and equal shifts
N=0
for b in (1,2,8,9,10):
 for vals in product((-9,-1,0,1,9),repeat=5):
    prev=10
    for d in (0,1,2,9,1000):
        acc=best=0
        for t,h in enumerate(vals,1):
            acc+=h*((t+d)**b-(t+d-1)**b)
            best=max(best,F(acc,(t+d)**b))
        assert 0<=best<=prev
        prev=best
        N+=1
print('signed prefix maxima',N)
# Rational rays with r=1. R^2 = p^2 + ((z-p^2/z)/2)^2
N=0
for b in (1,2,8,9,10):
 for P,Q in ((0,1),(3,5),(4,5),(5,13),(12,13),(99,101)):
    p=F(P,Q)
    for i in range(-20,21):
        u=F(i,20)
        for c in (F(0),F(8,9),F(9,10),F(19,21),F(9999,10000)):
            if u*u+p*p>c*c:continue
            z0=1+F(int((Q*Q-P*P)**0.5),Q)
            assert (z0-1)**2+p*p==1
            prev=((z0-1-u)/(1-c))**b
            for dz in [F(0),F(1,10**8),F(1,100),F(1),F(10000)]:
                z=z0+dz
                R=(z+p*p/z)/2
                q=z-R
                der=((q-u)/(R-c))**(b-1)*R/q
                assert prev>=der>=1
                prev=der
                N+=1
print('ray ratios',N)
N=0
for k in (2,4,6,7,8,12):
 for r in (F(0),F(1,D),F(1,2),F(1),F(1234567)):
    for eps in (-1,0,1):
        x=r**k+F(eps,D**(k+2))
        if x>=0:
            t=root_up(x,k)
            assert (t-F(1,D))**k<=x<t**k
            N+=1
print("root tests",N)
def at(d,k):
    return sum(F((-1)**i,(2*i+1)*d**(2*i+1)) for i in range(k))
assert F(314159,100000)<16*at(5,6)-4*at(239,7)<16*at(5,7)-4*at(239,6)<F(314160,100000)
B=F(33,32)**6*(1+F(65,1024))**9*(1+F(33,32))*F(100,92)**14*F(41,39)**4
assert B<17
err=F(2*24*32**4*128,180*32768**4)
print("Machin OK, modulus <17, Simpson",err,"padded units",100+int(10**18*err))
