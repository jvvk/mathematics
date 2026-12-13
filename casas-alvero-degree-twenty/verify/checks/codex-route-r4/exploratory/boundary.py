from flint import *
from itertools import product
F=fq_default_ctx(19,3,'a');x=fq_default_poly_ctx(F).gen()
h=15+16*x+2*x**3+5*x**4
R=[F.zero()]+[a for a,e in h.roots()]
print([(a,b) for a,b in product(R,repeat=2) if 15-14*b+112*a*b-56*a*a==0])
from seek11 import sv
V=[t for t in sv()[4] if t[0]==t[1]==t[3]==t[5]==t[6] and t[2]==0]
print(len(V),V[:10])
