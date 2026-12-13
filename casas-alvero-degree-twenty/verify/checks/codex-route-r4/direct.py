from tri import *
from p17m7 import Epoly
from series import matrixsolve
def ext(F,y,T,i,dx,dy):
 J=Js[i]
 k,l=(13,18) if i==4 else (14,18)
 Y={**y,k:dx,l:dy}
 print('ext',i,F.degree())
 P=T.context();x=P.gen();w=y[10];v=y[9];A=(T*x).monic()
 def ev(Z):
  b={20:P.one(),19:-P.one()}
  for j in range(18,6,-1):
   b[j]=-sum(C(20-j,r-j)*b[r]*(1 if j in J else Z.get(j,P.zero())**(r-j)*x**(max(0,r-11)-max(0,j-11))) for r in range(j+1,21)).truncate(3)
  def a(z):return sum(C(20,j)//19*b[j]*x**max(0,j-11)*z**(j-7) for j in range(7,19)).truncate(3)
  E=sum(C(20,j)//19*b[j]*x**max(0,11-j) for j in range(7,19))-1
  return [(20-x)*a(Z[j])-(20-x*Z[j])*Z[j]**12*a(P.one()) for j in active],E
 active=[j for j in Y if Y[j]!=0 and j!=7]
 Z={j:P([a]) for j,a in Y.items()}
 g,E=ev(Z)
 assert all(a[0]==0 for a in g) and E.truncate(2)==0
 cols=[[a[1]-b[1] for a,b in zip(ev({**Z,k:Z[k]+x})[0],g)] for k in active]
 delta=matrixsolve(list(zip(*cols)),[-a[1] for a in g])
 for k,a in zip(active,delta):Z[k]+=a*x
 g,E=ev(Z);assert all(a.truncate(2)==0 for a in g)
 def err(t,u):
  return E[2]+(10*t**2+18*t*dx-2*u**2+4*u*dy if i==4 else 12*t**2+14*t*dx)
 if i==4:
  M=A.compose(x+dy);S=P(M.coeffs()[::2])**2-x*P(M.coeffs()[1::2])**2
  assert A.gcd(S.compose(err(x,dy)/2)).degree()==0
 else:assert A.gcd(err(x,0)).degree()==0
if __name__=='__main__':
 for F,y,T,e in data():
  if F.degree() not in (9,11):continue
  x=T.context().gen();A=(T*x).monic();w=y[10]
  for i,k,l in [(4,1,2),(10,9,3)]:
   B=A.gcd(A.compose((k*w+l*x)/(k+l)))
   for z,m in B.roots():
    if z!=w:ext(F,y,T,i,z,(k*w+l*z)/(k+l))
