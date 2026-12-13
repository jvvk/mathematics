from outer17 import *
def higher():
 F=fq_default_ctx(19,1,'t');P=fq_default_poly_ctx(F);q=P.gen()
 def ev(d,z,A):
  Y={8:P.one(),10:P.one(),12:d,18:d,17:z}
  B={20:1,19:-1}
  for k in range(18,6,-1):
   y=1 if k in J else q*Y[k]
   B[k]=-sum(C(20-k,i-k)*B[i]*y**(i-k) for i in range(k+1,21))
  coeff=[A,-(B[8]//q)]+[C(20,i)//19*B[i]*q**(i-9) for i in range(9,19)]
  G=[(20-q)*c for c in coeff]+[-20*sum(coeff),q*sum(coeff)]
  E=sum(C(20,i)//19*B[i] for i in range(7,19))-1
  return 14*(B[7]//q)-q*A,sum(c*sum(d**l for l in range(i)) for i,c in enumerate(G)),sum(c*z**i for i,c in enumerate(G)),E//q
 from series import matrixsolve
 Y=[P.one(),P([8]),P([8])]
 for l in range(1,6):
  g=ev(*Y)
  cols=[[a[l]-b[l] for a,b in zip(ev(*[t+(q**l if j==i else 0) for j,t in enumerate(Y)]),g)] for i in range(3)]
  m=matrixsolve(list(zip(*cols))[:3],[-a[l] for a in g[:3]])
  Y=[a+b*q**l for a,b in zip(Y,m)]
  g=ev(*Y)
  assert all(t.truncate(l+1)==0 for t in g[:3])
  print(l,Y,g[3][l])
  if g[3][l]!=0:return
 assert False
def small():
 u,v=fmpz_mpoly_ctx.get(('u','v')).gens()
 # 8,10,17 nonzero, 18 different from all three
 for a,b,c,d in product([1,2],[0,1,2],[1,2],[0,2]):
  if d and (d in [a,c]):continue
  R=[0,u,v]
  Y={8:u,10:R[a],12:R[b],17:R[c],18:R[d]}
  B={20:1,19:-1}
  for k in range(18,6,-1):
   y=1 if k in J else Y[k]
   B[k]=-sum(C(20-k,i-k)*B[i]*y**(i-k) for i in range(k+1,21))
  def g(z):return sum(C(20,k)*B[k]*z**(k-7) for k in B)
  def elim(f):
   t=f.resultant(g(v),'v')
   return fmpz_poly([t[(i,0)] for i in range(t.degrees()[0]+1)])
  x=elim(g(1)).gcd(elim(g(u)))
  print(a,b,c,d,x.degree())
  assert x.degree()==0
if __name__=='__main__':higher();small()
