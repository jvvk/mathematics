from first17 import *
for I,d,a in table(Js[2]):
 E=Epoly(17,I,[k for k in I if k not in Js[2]])
 print(I,d,a,E[()]//17%17,{m:c%17 for m,c in E.items() if c%17 and len(m)==1})
