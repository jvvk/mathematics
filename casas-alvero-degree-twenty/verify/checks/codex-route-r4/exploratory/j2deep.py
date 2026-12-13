from ratios17 import *
from p17m7 import Epoly
E=Epoly(17,[12,13,14,16],[12,13,16])
print({m:c%17 for m,c in E.items() if c%17 and len(m)<=3})
for y in patterns17():
 if info(y)[0]:continue
 x=fmpz_mod_poly_ctx(17).gen()
 print(y,val(form(y),x).factor())
