from ratios17 import *
def orb17():
 t=fmpz_poly([0,1]);M=t*t+4*t-2
 F=fq_default_ctx(17,2,'a');P=fq_default_poly_ctx(F);x=P.gen()
 u=(x*x+4*x-2).roots()[0][0]
 def red(a):
  b=a%M
  return int(b[0])+int(b[1])*u
 def ev(v,w,q):
  y=[1,v,w,w,v];h=form(y,q)
  return [val(h,a)%M for a in [1,v,w]]
 V=ev(t,2*t,0)
 def div17(a):
  assert all(int(c)%17==0 for c in a.coeffs())
  return int(a[0])//17+int(a[1])//17*u
 dv,dw=[[div17(a-b) for a,b in zip(q,V)] for q in [ev(t+17,2*t,0),ev(t,2*t+17,0)]]
 dq=[red(a) for a in ev(t,2*t,1)]
 sol=matrixsolve(list(zip(dv,dw,dq)),[-div17(a) for a in V])
 assert sol[2]!=0
 R=sol[-1]
 for j in [0,30]:
  z=u+(12-j)/(6*R)
  assert z!=0 and val(form([1,u,2*u,2*u,u]),z)!=0
def late():
 q=-(15*3-16*16)*pow(15*3-16*8,-1,17)%17
 for j in [0,30]:
  z=(-3+(12-j)*pow(6*q,-1,17))%17
  assert q==12 and (j,z) in ((0,0),(30,1))

