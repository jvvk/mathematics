from probe import *
from p17m7 import Epoly
for I,d,b in table(Js[13]):
 U=[k for k in I if k not in Js[13]]
 E=Epoly(17,I,U)
 print(I,'const',E[()]//17%17)
 if min(I)==11:
  s,e=scaled(17,11,7,7)
  c='subst(diff(z*H,z),z,x10)'
  print(singular(s+'option(redSB);'+gb(e+['a',c],True)+'ring S=17,(z,a,x8,x9,x10),lp;ideal B=fglm(R,I);B;'))
  print([(m,c%17)for m,c in E.items() if c%17 and 11 in m][:10])
