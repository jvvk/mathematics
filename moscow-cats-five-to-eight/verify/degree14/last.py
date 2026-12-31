from flint import fmpz_poly,arb,ctx
from fractions import Fraction as F
ctx.prec=100
polys=[[1,0,1,0,0]+[-1]*5+[0,0,1,0,1],
       [1,1,0,0,0]+[-1]*5+[0,0,0,1,1],
       [1,1,1,0]+[-1]*7+[0,1,1,1]]
for p,(l,h) in zip(polys,[(8892,8893),(8964,8965),(9046,9047)]):
 roots=[z for z,m in fmpz_poly(p).complex_roots()]
 positive=[z for z in roots if z.imag.contains(0) and not z.real<0 and not z.real>1]
 assert len(positive)==1
 q=positive[0]
 assert q.imag==0 and q.real>arb(l)/10000 and q.real<arb(h)/10000
 z=next(z for z in roots if abs(z)<arb(926)/1000 and abs(1-z)>arb(6)/5)
 print(q,z)
 a,b,r=F(l,10000),F(h,10000),F(926,1000)
 t=(r/a)**53*(1/(9*(1-b))-1)+r**54/(1-r)
 print(float(t))
 assert t < F(81,100)
 assert F(81,100)+F(10,54)<1
