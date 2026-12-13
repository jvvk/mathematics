from probe import *
from p17m7 import Epoly
for i in (3,4,10):
 J=Js[i]
 E=Epoly(19,J,[])
 print(i, {m:c%19 for m,c in E.items() if len(m)==2 and c%19})
 b={19:-1,20:1}
 for k in range(18,6,-1):
  b[k]=-sum(C(20-k,j-k)*b[j] for j in b) if k in J else 0
 print({k:c%19 for k,c in b.items() if k in J})
