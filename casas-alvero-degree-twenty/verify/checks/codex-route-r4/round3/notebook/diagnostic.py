from initial import *
from flint import fmpz_mod_poly_ctx
J=(11,12,15,16,17)
x=fmpz_mod_poly_ctx(19).gen()
def E(z):
 Y={7:x,8:x,9:0,10:x,13:x*z,14:x,18:x}
 b={19:-1,20:1}
 for k in range(18,6,-1):
  a=1 if k in J else Y[k]
  b[k]=-sum(C(20-k,j-k)*b[j]*a**(j-k) for j in range(k+1,21))
 return sum(C(20,i)//19*b[i] for i in range(7,19))-1
print(E(1),E(0),E(-1))
H=15+16*x+2*x**3+5*x**4
print(H.factor(),H.gcd(12*x*x+14*x+18))
