from seek11 import *
def inner():
 F,y,T=later()
 z=fmpz_mod_poly_ctx(19).gen()
 f=z**4-3*z**3+9*z**2+3*z-9
 for g,k in f.factor()[1]+[(z,1)]:
  K=fq_default_ctx(modulus=g,var='t') if g.degree()>1 else fq_default_ctx(19,1,'t')
  v=K.gen() if g.degree()>1 else K(-int(g[0]))
  u= -9*v**3+2*v**2-3*v+1 if v!=0 else K(7)
  P=fq_default_poly_ctx(K);x=P.gen()
  b=-12*110*v+66*100*v**2
  h=14*(-13*b*u-78*110*u**2+286*100*u**3)-b*x+550*x**2-1500*x**3
  print(g,k,u,v,h.factor())
  for i in [3,10]:
   J=Js[i]
   def g10(w):
    A={11:P.one(),12:P([1 if i==10 else 0])}
    t=10+x; q=w*x**2
    Y={7:x*u,8:x*v,9:P.one(),10:t}
    for m in [10,9,8,7]:
     A[m]=-sum(C(20-m,k-m)*A[k]*Y[m]**(k-m)*q**max(0,k-11) for k in A)
    def eval(z):return sum(C(20,k)//19*A[k]*z**(k-7)*q**max(0,k-11) for k in A)
    return ((20-q)*eval(t)-(20-q*t)*t**12*eval(P.one())).truncate(3)
   print(i,g10(0),g10(1)-g10(0))
if __name__=='__main__':inner()
