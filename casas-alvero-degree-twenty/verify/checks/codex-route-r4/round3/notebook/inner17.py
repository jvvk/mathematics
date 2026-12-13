from arithmetic8 import *
from flint import fmpz_mod_poly_ctx
def h(k,z,u):
 B=-C(10,k-10)*u**(k-10)
 return C(20,8)//17*(-C(12,k-8)-66*B)+C(20,10)//17*B*z*z+C(20,k)//17*z**(k-8)
x=fmpz_mod_poly_ctx(17).gen()
def div(a):return sum((int(c)//17)*x**i for i,c in enumerate(a.coeffs()))
from flint import fmpz_poly
t=fmpz_poly([0,1]);M=t*t+6
def red(a):return sum(int(c)*x**i for i,c in enumerate(a.coeffs()))
b={20:1,19:-1,18:1,17:-1}
for i in range(16,7,-1):b[i]=-sum(C(20-i,k-i)*b[k] for k in range(i+1,21)) if i in [12,13,14,16] else 0
r=b[13]*pow(b[12],-1,17)%17
print(r,b)
for z in [1,t]:
 a=h(12,z,t)%M
 print(a,div(a),red(h(12,z,t).derivative()%M),red(h(13,z,t)%M)*r)
for u,v in product(range(17),repeat=2):
 q=u+v*x
 if (12*x*(div(h(12,t,t)%M)+q*red(h(13,t,t)%M)*r)-11*x*(div(h(12,1,t)%M)+q*red(h(13,1,t)%M)*r))%(x*x+6)==0:
  print('q',q)
  for z in [0,1,-1,x,-x]:print(z,[(12-i-6*q*z)%(x*x+6) for i in (0,30)])
