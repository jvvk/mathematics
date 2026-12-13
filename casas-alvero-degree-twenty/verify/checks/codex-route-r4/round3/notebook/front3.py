from extra7 import *
from flint import *
Y={7:1,8:0,9:0}
A=fmpz_mod_poly_ctx(19);z=A.gen()
print(h(10,Y))
for u,v in [(0,0),(1,0)]:
 a=h(10,{7:1,8:u,9:v})
 H=sum(c*z**i for i,c in enumerate(a))-sum(a)*z**12
 print(H,H.factor())
