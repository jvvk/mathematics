from flint import fmpz_mpoly_ctx,fmpz_poly
from probe import *
def end(J):
 u,v=fmpz_mpoly_ctx.get(('u','v')).gens()
 for a,b,c,d in product(range(2),repeat=4):
  Y={9:a*u,15:a*u,18:a*u,14:b*u,13:c*u,12:d*u,11:v}
  B={20:1,19:-1}
  for k in range(18,6,-1):
   y=1 if k in J else Y[k]
   B[k]=-sum(C(20-k,l-k)*B[l]*y**(l-k) for l in range(k+1,21))
  def g(z):return sum(C(20,k)*B[k]*z**(k-7) for k in B)
  def elim(f):
   R=f.resultant(v*g(v),'v')
   assert R.degrees()[1]==0
   return fmpz_poly([R[(i,0)] for i in range(R.degrees()[0]+1)])
  h=elim(g(1)).gcd(elim(g(u)))
  print(a,b,c,d,h.degree())
  assert h.degree()==0
if __name__=='__main__':end(Js[5])
