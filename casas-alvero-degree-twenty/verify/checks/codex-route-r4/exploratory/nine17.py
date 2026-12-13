from ratios17 import *
from p17m7 import Epoly
from math import lcm
def H(z,u):
 h=4*(156*u-78)-15*12*u*z+3*z**2
 return h-(4*(156*u-78)-15*12*u+3)*z**10
x=fmpz_mod_poly_ctx(17).gen()
for g,e in (x*H(x,x)).factor()[1]:
 F=fq_default_ctx(modulus=g,var='a') if g.degree()>1 else fq_default_ctx(17,1,'a')
 z=fq_default_poly_ctx(F).gen()
 u=F.gen() if g.degree()>1 else F(-int(g[0]))
 T=H(z,u)
 print(g,e,T(0),T.degree(),[(p.degree(),k) for p,k in T.factor()[1]])
for I,d,a in table(Js[2]):
 if min(I)!=9:continue
 E=Epoly(17,I,[i for i in I if i!=14]);print(I,d,a,[(m,c%17) for m,c in E.items() if len(m)==1 and c%17])
