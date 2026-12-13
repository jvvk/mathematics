from tri import *
from p17m7 import Epoly
def cubic(y,i):
 J=Js[i]
 Y={**y,**({13:10,18:10,12:10,17:10} if i==4 else {13:9,14:10,18:10})}
 ren={k:t for k,t in Y.items() if k>10}
 if i==4:ren[9]=10
 A=collect(Epoly(19,J,[]),ren)
 B={m:c%19 for m,c in A.items() if c%19 and len(m)<=3}
 assert min(map(len,B))==3
 if sum(c*prod(y[k] for k in m) for m,c in B.items())==0:
  assert y[8]==y[9]==y[10]
  A=collect(Epoly(19,J,[]),{k:10 for k in Y if k!=7})
  assert min(len(m) for m,c in A.items() if c%19)==4
  assert sum(c*prod(y[k] for k in m) for m,c in A.items() if len(m)==4 and c%19)!=0
