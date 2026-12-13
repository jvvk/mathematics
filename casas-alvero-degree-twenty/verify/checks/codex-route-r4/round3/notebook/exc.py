from base import *
from explorelib import labels
S=list(labels())
for J in Js[15:]:
 print(J)
 print([t for c,t in S if all(t[i-8]==c for i in J)])
 b={20:1,19:-1}
 for i in range(18,7,-1):b[i]=-sum(C(20-i,j-i)*b[j] for j in range(i+1,21)) if i in J else 0
 for k in range(8,19):
  if k in J: continue
  a={19:0,20:0}
  for i in range(18,7,-1):a[i]=-sum(C(20-i,j-i)*a[j] for j in range(i+1,21)) if i in J else (-(20-k)*b[k+1] if k==i else 0)
  print(k,a[8]%19,a[9]%19,sum(C(20,i)//19*a[i] for i in a)%19)
