from flint import *
from math import lcm
def h(z,u,v):
 b9=-11*v;b8=-12*b9*u-66*u**2;b7=-13*b8-78*b9-286
 return 14*b7-b8*z+5*b9*z*z+15*z**3
def H(z,u,v):return h(z,u,v)-h(1,u,v)*z**12
A=fmpz_mod_poly_ctx(19);x=A.gen()
def pairs():
 a=-H(x,x,0);b=H(x,x,1)+a
 print(a.gcd(b))
 b9=-11*a;b8=-12*b9*x-66*x*x*b;b7=-13*b8-78*b9-286*b
 pol=(14*b7*b**3-b8*a*b**2+5*b9*a*a*b+15*a**3*b)*b**9-(14*b7-b8+5*b9+15*b)*a**12
 for label,f in [('u0',x*H(x,0,x)),('u1',x*H(x,1,x)),('v0',a),('other',pol)]:
  for g,e in f.factor()[1]:
   if label=='other' and (b%g==0 or a%g==0 or g==x):continue
   if label=='v0' and (g==x or g==x-1):continue
   d=g.degree()
   F=fq_default_ctx(modulus=g,var='t') if d>1 else fq_default_ctx(19,1,'t')
   t=F.gen() if d>1 else F(-int(g[0]))
   def ev(p):return F([int(c) for c in (p%g).coeffs()])
   u,v=(F.zero(),t) if label=='u0' else (F.one(),t) if label=='u1' else (t,F.zero()) if label=='v0' else (t,ev(a)/ev(b))
   assert u*H(u,u,v)==0 and v*H(v,u,v)==0
   yield F,u,v,e
if __name__=='__main__':
 for F,u,v,e in pairs():
  T=H(fq_default_poly_ctx(F).gen(),u,v)
  print(F.degree(),F.degree()*lcm(*(g.degree() for g,e in T.factor()[1])),e,(int(u),int(v)) if F.degree()==1 else '-',T.gcd(T.derivative()).degree(),T(0)==0,flush=True)
