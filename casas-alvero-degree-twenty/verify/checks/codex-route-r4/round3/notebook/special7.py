from flint import *
from math import comb as C
X=fmpz_mod_poly_ctx(19).gen()
J=(10,11)
for k in [16,15,14]:
 for z in (0,1,2,3,7,11,14):
  Y={7:X,k:z*X}
  b={19:-1,20:1}
  for i in range(18,6,-1):
   b[i]=-sum(C(20-i,j-i)*b[j]*(1 if i in J else Y.get(i,0))**(j-i) for j in range(i+1,21))
  E=sum(C(20,i)//19*b[i] for i in range(7,19))-1
  print(k,z,E.truncate(5))
