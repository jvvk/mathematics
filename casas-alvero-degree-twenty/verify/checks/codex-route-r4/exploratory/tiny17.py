from probe import *
from p17m7 import Epoly
E=Epoly(17,[12,13,14,16],[12,13,16])
print('delta16',[(m,c%289) for m,c in E.items() if m and set(m)=={16}])
for k in [10,11,12]:
 print(k,(C(20,k)//17-C(20,7)//17*C(13,k-7))%289)
