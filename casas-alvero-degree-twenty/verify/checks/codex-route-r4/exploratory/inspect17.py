from orbits import *
def scaled17(Y):
 b={12:1}
 for k in range(11,6,-1):b[k]=-sum(C(20-k,j-k)*b[j]*Y[k-7]**(j-k) for j in b)
 h=[C(20,k)//17*b[k]%17 for k in range(7,13)]
 return h
for v in [(1,1,5,5),(1,-2,-2,-2),(-6,0,-6,0),(-6,-6,1,1),(-2,-2,6,6),(-7,-2,-2,-2),(-8,-8,-8,-8),(1,0,1,1)]:
 h=scaled17([1]+list(v))
 x=fmpz_mod_poly_ctx(17).gen()
 H=sum(c*x**i for i,c in enumerate(h))-sum(h)*x**10
 print(v,h,H.factor())
