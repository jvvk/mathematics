from probe import *
from flint import *
from p17m7 import Epoly
def test():
 J=Js[3];E=Epoly(19,J,[])
 F=fq_default_ctx(19,30,'t');P=fq_default_poly_ctx(F);x=P.gen()
 f=x**3+8*x*x+2*x+6
 H=15*(-100)*x**3+5*x**4-(15*(-100)+5)*x**12
 R=[F.zero()]+[a for a,e in H.roots() if a!=0]
 assert len(R)==10
 for v in [F(0),F(11),f.roots()[0][0]]:
  def inn(v):return -9*v**3+2*v**2-3*v+1 if v!=0 else F(7)
  u=inn(v)
  b=-12*110*v+66*100*v**2
  h=14*(-13*b*u-78*110*u**2+286*100*u**3)-b*x+550*x**2-1500*x**3
  ss=[F.zero()]+[a for a,e in h.roots()]
  assert sum(e for a,e in h.roots())==3 and 2 not in ss
  for a,c in product(ss,repeat=2):
   if 15+3*a-c==0:assert v==u==11 and a==8 and c==1
  def A(t):
   return (-b*x**2*t+550*x*t*t-150*(10+x)*t**3+5*t**4).truncate(3)
  def G(t,Q):
   q=Q*x**2
   return ((20-q)*A(t)-(20-q*t)*t**12*A(P.one())).truncate(3)
  assert G(10+x,0).truncate(2)==0
  Q=-G(10+x,0)[2]/(G(10+x,1)[2]-G(10+x,0)[2])
  assert Q!=0
  for a in R:
   if a.frobenius(2)!=a or a.frobenius()==a:continue
   c=a.frobenius()
   assert 150+2*a+2*c==0
   def root(a):
    t=P([a])
    for i in [1,2]:t-=G(t,Q)[i]/H.derivative()(a)*x**i
    return t
   L=15*(10+x)+2*(root(a)+root(c))
   print('L',L)
   for t in R:
    Y={7:0,8:0,9:1,10:10,12:a,15:a,17:c,14:t}
    e=L+Q*x**2*sum((k%19)*prod(Y[j] for j in m) for m,k in E.items() if len(m)==2)
    assert e!=0
