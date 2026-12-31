import json
from flint import fmpz_poly,arb
from fractions import Fraction as F
p=[1]*6+[0]+[-1]*7
assert [json.loads(l.split(' ',1)[1]) for l in open('a21')]==[p]
roots=[x for x,m in fmpz_poly(p).complex_roots()]
good=[z for z in roots if z.imag.contains(0) and not z.real<0 and not z.real>1]
assert len(good)==1
q=good[0].real
assert q>arb(9796)/10000 and q<arb(97963)/100000
z=next(z for z in roots if abs(z)<arb(92)/100 and z.real>0 and abs(1-z)>arb(9)/10)
R=F(9200,9796)
a=F(9796,10000)
b=F(97963,100000)
B=1/(21*(1-b))-1
C=F(69,100)
print(q,z,float(B),float(R**6))
assert R**6<C
for i in [1,2,4,5]:
 assert -(z**i).real<arb(69)/100*q**i
assert -(z**3).real<arb(78)/100
assert B-a**3<a**40
U=(1+F(92,100)**41)/(21*F(9,10))
print(float(C*B+U),float(F(78,100)+R**41*(B-a**3)+U))
assert C*B+U<1 and F(78,100)+R**41*(B-a**3)+U<1
