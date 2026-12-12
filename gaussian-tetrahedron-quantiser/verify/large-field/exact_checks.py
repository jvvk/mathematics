"""Recomputable exact rational arithmetic for the finite one-variable evaluations.
No optimisation, sampling, multidimensional certificate, or floating point is
used for any assertion in this file.
"""
import sys
if not __debug__:sys.exit('run without -O: the checks use assert')
from fractions import Fraction as Q
from math import factorial, comb

UPPERS=[106531,132117,145016,149727,149403,146042,140882,134700,
        127985,121055,114112,107289,100672,94314,88245,82483,77032,
        71893,67058,62519,58265,54283,50558]

def exp_lower(x,n=160):
    term=Q(1); out=term
    for j in range(1,n+1):
        term*=x/j; out+=term
    return out

def f40_upper(a):
    b=2*a/5+Q(1,2)
    poly=sum(Q(n-r-1)*b**n*a**r/Q(factorial(n)*factorial(r))
             for n in range(2,41) for r in range(n-1))
    return poly/exp_lower(a+b)

print('Poisson table: a, six-decimal upper, exact rational comparison')
for j,u in enumerate(UPPERS):
    a=Q(j,2); bound=Q(u,10**6)
    assert f40_upper(a)<bound
    print(f'{str(a):>4} {u/10**6:.6f} PASS')
tail=5*Q(5)**40/Q(factorial(40))/(1-Q(5,41))
assert tail<Q(1,10**18)
assert Q(65,24)>Q(27,10) # e > sum_{j=0}^4 1/j!
interpolation=Q(max(UPPERS),10**6)+Q(1,108)+Q(1,10**18)
assert interpolation<Q(159,1000)
# Tail a>=11: log(8/5)>6/13, e>27/10, e^(237/200)>16/5.
assert exp_lower(Q(237,200),4)>Q(16,5)
tail_a=Q(5,16)*Q(325,648)
assert tail_a<Q(159,1000)
print('series tail < 1e-18: PASS')
print('interpolation < .159: PASS',float(interpolation))
print('Chernoff tail < .159: PASS',float(tail_a))

# Machin's identity gives pi bounds by alternating arctan sums.
def atan_sum(x,n):
    return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n+1))
pi_lo=16*atan_sum(Q(1,5),7)-4*atan_sum(Q(1,239),2)
pi_hi=16*atan_sum(Q(1,5),4)-4*atan_sum(Q(1,239),1)
assert pi_lo>Q(31415926,10**7)
assert pi_hi<Q(3927,1250)
a_lo=Q(1,3)+Q(1,162)+Q(1,3240)+Q(5,244944)
w2_lo=12*(Q(3927,1250)/2+a_lo)**2/Q(3927,1250)**3
assert w2_lo>Q(883,625)
print('w^2 > 1.4128: PASS',float(w2_lo))

# Odd Taylor majorant with expansion centre m^2+L+13.
def moments(q,n):
    kap=[Q(0),Q(0)]+[Q(2**(r-1)*factorial(r-1))*(1+r*q) for r in range(2,n+1)]
    mu=[Q(1),Q(0)]
    for r in range(2,n+1):
        mu.append(sum(Q(comb(r-1,j-1))*kap[j]*mu[r-j] for j in range(2,r+1)))
    return mu

def taylor_factor(q,L,n,shift):
    A=q+L+shift; mu=moments(q,n); d=1-shift
    coeff=Q(1); total=Q(1)
    for j in range(1,n+1):
        coeff*=(Q(1,2)-(j-1))/j
        moment=sum(Q(comb(j,k))*mu[k]*d**(j-k) for k in range(j+1))
        total+=coeff*moment/A**j
    return total
m=Q(11,2);q=m*m;L=Q(852,625);A=q+L+13
R=taylor_factor(q,L,13,Q(13)); H=A*R*R-q
assert R>0
assert Q(141212,10**5)<H<Q(141213,10**5)
assert H<Q(883,625)
print('at m=11/2, B13^2-m^2 in (1.41212,1.41213): PASS')
print('display only',float(H))

# Rational interval arithmetic for the single Z4 counterexample.
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return (-a[1],-a[0])
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    p=[x*y for x in a for y in b];return (min(p),max(p))
def div(a,b):
    assert b[0]>0
    return mul(a,(1/b[1],1/b[0]))
def point(a):return (Q(a),Q(a))
def dec(a):return Q(str(a))
def sqrt_enclose(a,lo,hi):
    lo,hi=dec(lo),dec(hi)
    assert lo>0 and lo*lo<a[0] and hi*hi>a[1]
    return lo,hi

def cos_bounds(x):
    # alternating terms have decreasing magnitudes from term j=1 onward;
    # the two truncations below enclose cos on the needed interval [0,3].
    assert 0<x<3
    S=lambda n:sum((-1)**j*x**(2*j)/Q(factorial(2*j)) for j in range(n+1))
    return S(17),S(16)
def acos_enclose(x,lo,hi):
    lo,hi=dec(lo),dec(hi)
    assert cos_bounds(lo)[0]>x[1] and cos_bounds(hi)[1]<x[0]
    return lo,hi
pi=(pi_lo,pi_hi)
sqrt37=sqrt_enclose(point(37),'6.082762530298','6.082762530299')
sqrt3=sqrt_enclose(point(3),'1.732050807568','1.732050807569')
la=sqrt_enclose(point(Q(18,5)),'1.897366596101','1.897366596102')
lb=mul(point(Q(3,5)),sqrt3)
beta_a=acos_enclose(point(-Q(17,37)),'2.048182848','2.048182850')
beta_b=acos_enclose(neg(div(point(1),sqrt37)),'1.735945000','1.735946000')
vertex=acos_enclose(point(Q(17,20)),'0.554811000','0.554812000')
# c=(2pi)^(-3/2), computed by an enclosing square root of 2pi.
sqrt2pi=sqrt_enclose(mul(point(2),pi),'2.506628264','2.506628300')
c=div(point(1),mul(mul(point(2),pi),sqrt2pi))
p=div(sub(mul(point(2),pi),mul(point(3),vertex)),mul(point(4),pi))
s= sub(point(Q(4,5)),mul(point(Q(9,5)),p))
W0=mul(mul(point(3),c),add(mul(beta_a,la),mul(beta_b,lb)))
Theta=mul(mul(mul(mul(point(3),c),beta_a),la),point(Q(9,10)))
third=neg(div(mul(point(Q(243,100)),sqrt3),mul(pi,sqrt37)))
m=Q(53,50)
P4=add(add(add(add(W0,mul(point(m),s)),mul(point(m*m/2),Theta)),mul(point(m**3/6),third)),div(point(Q(9,5)*m**4/24),sqrt2pi))
assert P4[0]>Q(15989,10000)
# target < 1.5927 from w^2 < 1.4129.
a_hi=Q(339837,10**6)
# sin .339837 > 1/3 proves arcsin(1/3)<.339837.
sin_lower=sum((-1)**j*a_hi**(2*j+1)/Q(factorial(2*j+1)) for j in range(6))
assert sin_lower>Q(1,3)
w2_hi=12*(pi_lo/2+a_hi)**2/pi_lo**3
assert w2_hi<Q(14129,10000)
assert m*m+w2_hi<Q(15927,10000)**2
print('Z4 witness P4>1.5989, target<1.5927: PASS')
print('P4 interval, display only',tuple(float(v) for v in P4))
# Local ZQ obstruction, using only one-variable trigonometric evaluations.
alpha=acos_enclose(point(-Q(1,3)),'1.910633235','1.910633237')
l0=sqrt_enclose(point(Q(8,3)),'1.632993161855','1.632993161856')
B=sub(point(Q(3,4)),div(sqrt3,mul(point(2),pi)))
H=mul(mul(point(3),c),sub(div(mul(point(10),alpha),mul(mul(l0,l0),l0)),div(sqrt3,point(4))))
S=div(mul(B,B),H)
w2=div(mul(point(12),mul(alpha,alpha)),mul(mul(pi,pi),pi))
w=sqrt_enclose(w2,'1.1886202','1.1886204')
cminus=sub(sub(div(point(1),w),div(point(1),mul(point(4),mul(mul(w,w),w)))),div(w,point(3)))
assert S[0]>Q(29868,100000)
assert cminus[1]<Q(29624,100000)
assert S[0]>cminus[1]
cminus106=sub(cminus,div(point(Q(53,50)**2-1),mul(point(4),mul(mul(w,w),w))))
assert cminus106[0]>Q(27,100)
print('local ZQ fails at m_star=1, hence at 1.06: PASS')
print('S interval, display only',tuple(float(v) for v in S))
print('c_star(1)-w/3 interval, display only',tuple(float(v) for v in cminus))
print('ALL EXACT CHECKS PASSED')
