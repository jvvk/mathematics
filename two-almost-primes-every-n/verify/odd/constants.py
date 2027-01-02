if not __debug__: raise SystemExit("run without -O: assertions are part of the proof")
from fractions import Fraction as F
from math import factorial, isqrt
from functools import lru_cache
Q=10**22
def up(x,y):return -(-x//y)
def at(t):
    return sum(2*t**j/j for j in range(1,51,2))
l2=at(F(1,3))
assert F(3,3**51*51)<F(1,10**25)
@lru_cache(None)
def log(x):
    # lower; positive rational >=1, below 2**1000
    t=F(x);k=0
    assert x>=1
    while t>=2:t/=2;k+=1
    assert k<1000
    return k*l2+at((t-1)/(t+1))
def U(x):return log(x)+F(1,Q)
def exp(x):
    x=F(x);assert 0<=x<=50
    return sum(x**j/factorial(j) for j in range(201))
def E(x):
    x=F(x);return exp(x)+2*x**201/factorial(201)
def atan(x):
    return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(16))
pi=16*atan(F(1,5))-4*(atan(F(1,239))+F(1,239)**33)
assert pi>F('3.14159')
assert F(693147180559,10**12)<l2<U(2)<F(693147180560,10**12)
assert exp(28)>10**12 and E(29)<4*10**12 and E(14)<1203000
assert exp(14)>1200000 and exp(14)>1000000 and E(22)<4*10**9
assert 2+sum(Q//i for i in range(1,10001))*F(1,Q)+F(10000,Q)-log(10000)-log(4*pi)<F('.047')
assert F('.047')/(1-F('.047')/4)<F('.05')
def primes(n):
    m=bytearray(n+1)
    for p in range(2,n+1):
        if not m[p]:
            yield p
            for j in range(p*p,n+1,p):m[j]=1
# sum log p/(p^sigma-1), bound tail by all integers w factor
def zratio(s):
    n=10000
    f=s-1
    v=0
    for p in primes(n):
        # log upper via a short fixed point series
        k=p.bit_length()-1
        t=up((p-2**k)*Q,p+2**k)
        l=k*up(Q*U(2),1)+sum(up(2*t**j,j*Q**(j-1)) for j in range(1,51,2))+1
        # exp lower via 32 halvings in argument (divide by 32 once)
        a=(l-100)*s//32
        e=Q
        for j in range(32,0,-1):e=Q+e*a//Q//j
        for j in range(5):e=e*e//Q
        v+=up(Q*l,e-Q)
    return F(v,Q)+F(1001,1000)*(U(n)+1/f)/f/exp(f*log(n))
a=zratio(F(2));c=zratio(F('2.43'))
print('upper -zeta prime/zeta x1e6',up(a*10**6,1),up(c*10**6,1))
assert a-log(pi)/2+U(F('1.5'))/2<F('.21')
assert c-log(pi)/2+U(F('1.715'))/2<F('.065')
assert F('.065')/F('1.93')<F('.034')
assert F(1,2)/F('1.93')<F('.2591')
assert F('1.93')**2<F('1.5')*F('2.5')
assert F('.2')+U(F(300,193))/2+F('.5')<F('.95')
assert U(2)/4<F('.174') and (F(1,3)+F(9,4*243))/(2*pi)<F('.055')
assert F('1.415')**2>2 and 6*F('1.415')*(F('.26')*U(2)+F('.04'))<F('1.92')
assert 6*F('1.415')*F('.52')<F('4.42') and 6*F('1.415')*F('.5')<5
# reciprocal corrections
v=0
for p in primes(10000):
    u=F(Q,isqrt(p*Q*Q))
    v+=up(Q*u**3/(3*(1-u)),1)
assert F(v,Q)+F(2,3*99)<1
print('higher power majorant x1e6',up((F(v,Q)+F(2,297))*10**6,1))
assert F(2,14)/exp(7)+F('.842')/22**3+F(5,1199998)<F('.00024')
assert E('.00024')<F('1.00027') and F(1199999,1199998)<F('1.000001')
assert F(2*10,125)/exp(F('6.25'))+F(5,250000)<F('.001')
assert exp(F('12.5'))>250000
# square tail by periodicity of primes > 29; bound C(t) <= density*t + 1024
prod=F(1)
for p in primes(29): prod*=F(p-1,p)
assert prod+F(1024,1200000)<F('.16')
# interval overlap and finite counter bounds
assert 2*E(29)<8*10**12 and E(14)<1203000
assert log(23)>3
assert exp(F('8.5'))>4800
print('constants checked')
