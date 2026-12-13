from branch9 import *
def slopes():
 p=fmpz_mod_poly_ctx(19).gen(); f=p**3+8*p**2+2*p+6
 F=fq_default_ctx(modulus=f,var='t');x=fq_default_poly_ctx(F).gen()
 for v in [F(0),F(11),F.gen()]:
  u=-9*v**3+2*v**2-3*v+1 if v!=0 else F(7)
  b=-12*110*v+66*100*v**2
  h=14*(-13*b*u-78*110*u**2+286*100*u**3)-b*x+550*x**2-1500*x**3
  R=[a for a,e in h.roots()]+[F.zero()]
  for a,b in product(R,repeat=2):
   if 15+3*a-b==0:print(v,a,b)
slopes()
