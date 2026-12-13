from base import *
p=17
def h(k,z,u):
 b10=-C(10,k-10)*u**(k-10)
 b8=-C(12,k-8)-66*b10
 return (C(20,8)//17*b8+C(20,10)//17*b10*z*z+C(20,k)//17*z**(k-8))%17
from flint import fmpz_mod_poly_ctx
x=fmpz_mod_poly_ctx(17).gen()
s=open('h17.py').read().split('from flint')[0].replace('%17','');exec(s)
for z in [1,x]:
 a=h(12,z,x); b=h(13,z,x)
 print(a,b,a.derivative()%(x*x+6),b%(x*x+6))
print((h(12,1,x).derivative()*h(13,x,x)-h(12,x,x).derivative()*h(13,1,x))%(x*x+6))
