from probe import *
from p17m7 import Epoly,collect
for i,J in enumerate(Js):
 print(i,J)
 for p in ([19,17] if i in (2,12,14) else [19]):
  for I in ([J] if p==19 else [I for I,d,a in table(J) if min(I)>8 or not d]):
   E=Epoly(p,I,[k for k in I if k not in J])
   # p19 top sign yes
   print(p,I,E[()]//p%p,[(m,c%p) for m,c in E.items() if len(m)==1 and c%p],[(m,c%p) for m,c in E.items() if len(m)==2 and c%p])
