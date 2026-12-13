from extra7 import *
from itertools import product
J=(7,8,10,16,17)
b={19:-1,20:1}
for k in range(18,6,-1):b[k]=-sum(C(20-k,i-k)*b[i] for i in range(k+1,21)) if k in J else 0
print('B',[(k,b[k]%19) for k in J],lin(J))
for k in [9,15,18]:
 a={19:0,20:0}
 for j in range(18,6,-1):
  a[j]=-sum(C(20-j,i-j)*a[i] for i in range(j+1,21)) if j in J else -(j==k)*(20-k)*b[k+1]
 print('b7',k,a[7]%19)
for c,t in labels(7):
 if all(t[k-7]==c for k in J):
  print(c,t);break
