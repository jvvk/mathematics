from ratios17 import *
x=fmpz_mod_poly_ctx(17).gen()
print((x**3+x**2+6*x-5).factor())
for u in range(17):
 y=[0,0,0,1,u];f=form(y);D=sum(f)%17;f[-1]=-D
 if u*val(f,u)%17==0:print(u,D,info(y),sum(c*x**i for i,c in enumerate(f)).factor())
