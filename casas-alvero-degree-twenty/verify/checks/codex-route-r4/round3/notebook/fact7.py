from flint import *
from initial import *
x=fmpz_mod_poly_ctx(19).gen()
def H(z,u):return (8*u+4)*z**12+5*z*z-7*z*u-u-9
for g,e in (x*H(x,x)).factor()[1]:
 K=fq_default_ctx(modulus=g,var='a') if g.degree()>1 else fq_default_ctx(19,1,'a')
 u=K.gen() if g.degree()>1 else K(-int(g[0]))
 P=fq_default_poly_ctx(K)
 print(g,e,[(z.degree(),b) for z,b in H(P.gen(),u).factor()[1]],H(K.zero(),u))
print((-7*x**12-x+8).factor())
print(H(x,12).factor())
