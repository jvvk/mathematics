"""Outward integer bounds for the two integrals, with exact rational startup."""
from fractions import Fraction
from math import factorial

s=32
a=3*sum(Fraction((-s)**k,k*factorial(k)) for k in range(1,162))
def lower_exp(x):
    return sum(x**k/factorial(k) for k in range(82))
assert a<0 and 2**46 < sum(Fraction(s**k,factorial(k)) for k in range(90))
c=Fraction(29498,10**6)
assert s**3*(lower_exp(a)-Fraction(1,2**46)) > 6*c
print("F(1) >",c)

N=28000
B=10**20
F=[int(B*c*i**3/N**3) for i in range(N+1)]
sum_all=sum(F)
recent=sum_all
for i in range(N+1,15*N+1):
    recent-=F[i-N-1]
    value=(sum_all+3*recent)//i
    F.append(max(F[-1],value))
    recent+=F[-1]
    sum_all+=F[-1]
print("grid",N,"lower endpoint at t=6.5", F[13*N//2],"/",B)
def ceil_div(a,b):
    return (a+b-1)//b
# v=14. Integral for Buchstab loss, r in [14,30], mesh 2/N
loss=0
for j in range(14*N,30*N,2):
    f=F[(j-N)//2]
    loss+=ceil_div(B*6*(j+2)**2*(B-f),14**3*N**3*f)
print("Buchstab loss through 30 <=",loss,"/",B)
# limiting mgf at 1 < exp(4)
assert 3*(sum(Fraction(1,k*factorial(k)) for k in range(1,10))+Fraction(2,factorial(10)))<4
# tail r>=30: exp(4-(r-1)/2) <= exp(-10.5) use 1/30000
assert sum(Fraction(21,2)**k/factorial(k) for k in range(30))>30000
tail=Fraction(3*2*(30**2+4*30+8),14**3*29999)
print("tail <=",tail)
assert Fraction(loss,B)+tail<Fraction(449,100000)   # paper: L < 0.00449
# Richert cost, w in [1/14,3/4], mesh 1/N
cost=0
for j in range(N//14,3*N//4):
    f=F[7*(N-j-1)]
    cost+=ceil_div(B**2*(3*N-4*j),j*N*f)
print("Richert cost <=",cost,"/",B)
assert 10000*cost<=47912*B   # paper: B0 <= 4.7912
print('OK: L < 0.00449 and B0 <= 4.7912')
