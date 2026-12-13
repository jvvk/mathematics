from base import *
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
A=fmpz_mod_poly_ctx(19);x=A.gen()
def h(z,u,v,w=1):
 b10=-10*v
 b9=-(11*b10*u+55*u*u)
 b8=-(12*b9*w+66*b10*w*w+220*w**3)
 return -b8+5*b9*z+15*b10*z*z+5*z**3
def H(z,u,v,w=1):
 return h(z,u,v,w)-h(1,u,v,w)*z**11
def pairs():
 a=-H(x,x,0);b=a+H(x,x,1)
 print('gcd',a.gcd(b))
 pol=b**14*0
 # b^12 H(a/b,u,a/b)
 def val(z,t):
  return h(z,x,0)*b+(h(z,x,1)-h(z,x,0))*a
 b10=-10*a;b9=-11*b10*x-55*x*x*b;b8=-12*b9-66*b10-220*b
 pol=( -b8*b**3+5*b9*a*b**2+15*b10*a**2*b+5*a**3*b)*b**8-val(1,1)*a**11
 for label,f in [('u0',H(x,0,x)*x),('u1',H(x,1,x)*x),('v0',a),('other',pol)]:
  for g,e in f.factor()[1]:
   if label=='other' and (b%g==0 or a%g==0 or g==x):continue
   if label=='v0' and (g==x or g==x-1):continue
   d=g.degree()
   F=fq_default_ctx(modulus=g,var='t') if d>1 else fq_default_ctx(19,1,'t')
   t=F.gen() if d>1 else F(-int(g[0]))
   def ev(p):return F([int(c) for c in (p%g).coeffs()])
   u,v=(F.zero(),t) if label=='u0' else (F.one(),t) if label=='u1' else (t,F.zero()) if label=='v0' else (t,ev(a)/ev(b))
   assert u*H(u,u,v)==0 and v*H(v,u,v)==0
   yield F,u,v,F.one(),e
 F=fq_default_ctx(19,1,'t');yield F,F.one(),F(10),F.zero(),1
if __name__=='__main__':
 for F,u,v,w,e in pairs():
  P=fq_default_poly_ctx(F);z=P.gen();T=H(z,u,v,w)
  print(F.degree(),(int(u),int(v),int(w)) if F.degree()==1 else '-',e,'H',T.degree(),T.gcd(T.derivative()).degree(),T(0)==0, 'factors',[(g.degree(),k) for g,k in T.factor()[1]])
