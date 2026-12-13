from ratios17 import *
from p17m7 import Epoly
b={20:1,19:-1,18:1,17:-1}
for k in range(16,6,-1):b[k]=-sum(C(20-k,j-k)*b[j] for j in range(k+1,21)) if k in (12,13,14,16) else 0
print({i:k%17 for i,k in b.items()})
for i in (12,13,14,16):
 print(i,[(k,(-C(20-k,i-k)*b[i])%17) for k in range(11,i)])
for k in [12,13,14,15,16]:
 print(k,[(n,sum(C(20-k,j-k)*C(j-k,n)*b[j] for j in range(k+1,21))%17) for n in (1,2,3)])
