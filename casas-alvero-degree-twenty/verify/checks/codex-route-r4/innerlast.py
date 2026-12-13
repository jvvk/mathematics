from probe import *
from flint import *
from p17m7 import Epoly
def check_inner():
 F=fq_default_ctx(19,10,'t');P=fq_default_poly_ctx(F);x=P.gen()
 def ev(u,z):
  b={11:x,10:-100-10*x,9:P([110])}
  for i in [8,7]:b[i]=-sum(C(20-i,j-i)*b[j]*u**(j-i) for j in b)
  return sum(C(20,i)//19*b[i]*z**(i-7) for i in b).truncate(2)
 t=P([11]);a=ev(t,t)[1]
 U=t-a/(ev(t+x,t+x)[1]-a)*x
 def lift(z):
  t=P([z]);a=ev(U,t)[1]
  return t-a/(ev(U,t+x)[1]-a)*x
 a,b=lift(8),lift(1)
 print(U,a,b)
 H=15*(-100)*x**3+5*x**4-(15*(-100)+5)*x**12
 E=Epoly(19,Js[3],[])
 Q=9*pow(2,-1,19)
 for z in [F.zero()]+[r for r,e in H.roots() if r!=0]:
  y={7:0,8:0,9:1,10:10,12:0,15:0,17:1,14:z}
  er=15*(10+x)+3*x*a-x*b+2+Q*x**2*sum(c*prod(y[k] for k in m) for m,c in E.items() if len(m)==2)
  if er==0:assert z==10

