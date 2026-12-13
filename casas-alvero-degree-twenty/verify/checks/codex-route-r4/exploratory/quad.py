from probe import *
from p17m7 import Epoly
for i in (3,4,10,11):
 J=Js[i];D=Epoly(19,J,[])
 print(i,{m:c%19 for m,c in collect(D,{k:10 for (k,),c in [(m,c) for m,c in D.items() if len(m)==1 and c%19]}).items() if len(m)==2 and c%19})
