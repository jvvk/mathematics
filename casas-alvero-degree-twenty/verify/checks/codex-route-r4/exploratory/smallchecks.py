from probe import *
for i in range(10,14):
 a=(C(20,i)-C(13,i-7)*C(20,7))//17
 print(i,a,a%289,a%17)
from p17m7 import Epoly
for i in [2,12,13]:
 print('sets',i,Counter(min(t) for t,_,_ in table(Js[i])))
