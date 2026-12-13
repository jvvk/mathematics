from probe import *
from p17m7 import Epoly
for I,d,b in table(Js[13]):
 U=[k for k in I if k not in Js[13]]
 E=Epoly(17,I,U)
 if min(I)==7:continue
 L={14:10} if min(I)==11 else {14:9,11:9}
 for k in range(min(I)-2,6,-1):
  A=collect(E,L,U)
  l=min(len(m) for m,c in A.items() if c%17)
  print(I,k,{m:c%17 for m,c in A.items() if c%17 and len(m)==l})
  L[k]=min(I)-1
 print({m:c%17 for m,c in collect(E,L,U).items() if c%17})
