from probe import *
from p17m7 import Epoly
from flint import *
for i in [3,4,10]:
 J=Js[i];D=Epoly(19,J,[])
 L={m[0]:c%19 for m,c in D.items() if len(m)==1 and c%19}
 F=fq_default_ctx(19,2,'a');x=fq_default_poly_ctx(F).gen()
 R=[a for a,k in (x**8-1).roots()]
 h=15+16*x+2*x**3+5*x**4
 print(i,h.factor(),L)
 for t in product([0]+R,repeat=len(L)-1):
  if next((a for a in t if a!=0),0)!=1:continue
  if sum(k*a for k,a in zip(list(L.values())[:-1],t))==0:print(t)
