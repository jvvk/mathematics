from base import *
from flint import fq_default_ctx,fq_default_poly_ctx
F=fq_default_ctx(17,2,'a');z=fq_default_poly_ctx(F).gen()
R=[F.zero()]+[a for a,b in (z**3-1).roots()]
for idx in [14,15,16,17]:
 J=Js[idx]
 for t in product(*[[F.zero()] if i in J else R for i in range(8,17)]):
  b={20:F.one(),19:F.zero(),18:F.zero(),17:-F.one()}
  for k in range(16,7,-1):
   b[k]=-sum(C(20-k,i-k)*b[i]*t[k-8]**(i-k) for i in range(k+1,21))
  if sum(C(20,k)//17*b[k] for k in range(8,17))-(C(20,17)-1)//17==0:
   print(idx,t)
