from base import *
from flint import *
J=Js[15]
# c=X, y9=y17=1
def err(c,x,y):
 b={19:-c,20:1}
 for k in range(18,7,-1):
  a=c if k in J else 1 if k in (9,17) else x if k==12 else y
  b[k]=-sum(C(20-k,i-k)*b[i]*a**(i-k) for i in range(k+1,21))
 return sum((C(20,k)-C(3,k-17) if k>=17 else C(20,k))//17*b[k] for k in b)
x=fmpz_mod_poly_ctx(17).gen()
print(err(x,0,0),err(x,x,0),err(x,0,x),err(x,x,x),err(0,0,0)//17%17)
print((3*x-12*15-(3-12*15)*x**9).factor())
for i in [1,2,3,4]:print(i,[int(err(x,a*x,0)[i]) for a in range(5)],[int(err(x,0,a*x)[i]) for a in range(5)])
