from probe import *
from flint import *
from series import matrixsolve
def last():
 F=fq_default_ctx(19,1,'t');P=fq_default_poly_ctx(F);x=P.gen()
 def ev(u,a,b,Q):
  q=Q*x**2
  Z={7:x*u,8:x*u,9:P.one(),10:10+x,12:x*a,14:10+x,15:x*b,17:P.one()}
  B={20:P.one(),19:-P.one()}
  for j in range(18,6,-1):
   B[j]=-sum(C(20-j,i-j)*B[i]*(1 if j in Js[3] else Z[j]**(i-j)*q**(max(0,i-11)-max(0,j-11))) for i in range(j+1,21)).truncate(11)
  def A(z):return sum(C(20,i)//19*B[i]*z**(i-7)*q**max(0,i-11) for i in range(7,19)).truncate(11)
  def G(z):return ((20-q)*A(z)-(20-q*z)*z**12*A(P.one())).truncate(11)
  E=sum(C(20,i)//19*B[i]*q**max(0,11-i) for i in range(7,19))-1
  return [G(z)//x**3 for z in [x*u,x*a,x*b]]+[G(10+x)//x**2],E
 W=[P([a]) for a in (11,8,1,14)]
 g,E=ev(*W);assert all(a[0]==0 for a in g)
 cols=[[a[1]-b[1] for a,b in zip(ev(*[y+x if i==j else y for j,y in enumerate(W)])[0],g)] for i in range(4)]
 for l in [1,2,3]:
  W=[a+t*x**l for a,t in zip(W,matrixsolve(list(zip(*cols)),[-a[l] for a in g]))]
  g,E=ev(*W)
  print(l,W,E.truncate(l+4))
  assert all(a.truncate(l+1)==0 for a in g)
 assert E[5]==5
