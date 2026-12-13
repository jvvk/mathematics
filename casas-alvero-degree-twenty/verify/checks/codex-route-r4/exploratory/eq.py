from probe import *
from p17m7 import Epoly
from flint import *
J=Js[5];E=Epoly(19,J,[])
D=collect(E,{15:9,18:9})
print([(m,c%19) for m,c in D.items() if len(m)<=2])
x=fmpz_mod_poly_ctx(19).gen();H=17-14*x-3*x**12
print(H.factor(),(H*x).gcd(sum(c*x**m.count(14) for m,c in D.items() if len(m)==2)))
