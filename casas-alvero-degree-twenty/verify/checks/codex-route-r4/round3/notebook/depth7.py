from flint import fmpz_poly
from math import comb as C
def exact(J,Y):
 X=fmpz_poly([0,1]);b={19:-1,20:1}
 for k in range(18,6,-1):
  y=1 if k in J else X if Y[k] else 0
  b[k]=-sum(C(20-k,j-k)*b[j]*y**(j-k) for j in range(k+1,21))
 def g(z):return sum(C(20,j)*b[j]*z**(j-7) for j in range(7,21))
 return g(1).gcd(g(X))
for J in [(7,8,10,12,14,16,18),(7,8,10,13,16,17,18)]:
 print(exact(J,{i:i==11 for i in range(7,19)}))
