from probe import *
from flint import *
x=fmpz_mod_poly_ctx(19).gen()
h=lambda z:5*(110*x-55)-150*x*z+5*z**2
H=h(x)-h(1)*x**10
print(H,H.derivative()(10),H.derivative().derivative()(10))
