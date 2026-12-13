from probe import *
from p17m7 import Epoly
for i in [5,17]:
 J=Js[i];print(i,J)
 for j in range(7,19):
  if j in J:continue
  b={19:-1,20:1}
  for k in range(18,6,-1):
   b[k]=-sum(C(20-k,l-k)*b[l] for l in range(k+1,21)) if k in J else 0
  d={20:0,19:0}
  for k in range(18,6,-1):
   d[k]=-sum(C(20-k,l-k)*d[l] for l in range(k+1,21)) if k in J else -(20-k)*b[k+1] if k==j else 0
  print(j,b[7]%361,d[7]%19,sum(C(20,k)//19*d[k] for k in d)%19)
 if i==17:print([(c,t) for c,t in labels(7) if all(t[k-7]==c for k in J)])
