from probe import *
from p17m7 import Epoly
for i in (4,10):
 J=Js[i];D=Epoly(19,J,[])
 ren={13:10,18:10,12:10,17:10,9:10} if i==4 else {13:9,14:10,18:10}
 print(i,{m:c%19 for m,c in collect(D,ren).items() if len(m)<=4 and c%19})
