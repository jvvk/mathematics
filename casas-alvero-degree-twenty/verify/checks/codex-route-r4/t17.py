from outer17 import *
def run():
 for diag in [False,True]:
  a=8 if diag else 0
  Y={8:1,10:1 if diag else 0,12:1 if diag else 6,18:1 if diag else 8}
  def H(x):return a+144*x+60*x**2-(a+204)*x**12
  from math import lcm
  x=fmpz_mod_poly_ctx(19).gen()
  n=lcm(*(p.degree() for p,e in H(x).factor()[1]))
  F=fq_default_ctx(19,n,'t');P=fq_default_poly_ctx(F);q=P.gen()
  for z,e in H(q).roots():
   for which in ([8,18] if diag else [0]):
    if diag:
     # y8=y10=q. y12 is equal to 8 or 18. from b7=O(q^2) solve z18 through order 1
     def obs(Y):
      b,E,G=evals(Y,q)
      return 14*b-a*q*q,E
     def Z(t):
      d=P.one()+q*t
      return {8:P.one(),10:P.one(),12:d if which==18 else P.one(),18:d,17:P([z])}
     r,w=obs(Z(0));s,v=obs(Z(1))
     t=-r[2]/(s[2]-r[2])
     if obs(Z(t))[1][2]==0:assert z==8 and which==18 and t==16
    else:
     # derivative at z18=8 zero. G(8) involves a. linearized system in z10,z12,z18,a at fixed z17
     def ev(X):
      b,E,G=evals(X,q)
      def A(t):return sum(C(20,i)//19*B[i]*q**(i-9)*t**(i-7) for i in range(9,19))
      B={20:1,19:-1}
      for k in range(18,7,-1):
       y=1 if k in J else q*X[k]
       B[k]=-sum(C(20-k,i-k)*B[i]*y**(i-k) for i in range(k+1,21))
      def h(t):return X[7]-(B[8]//q)*t+A(t)
      def g(t):return (20-q)*h(t)-(20-q*t)*t**12*h(1)
      return [14*(b//q)-q*X[7],E//q]+[g(X[k]) for k in [10,12,18]]
     U={k:P([v]) for k,v in Y.items()};U.update({17:P([z]),7:P.zero()})
     f=ev(U)
     for k in [7,10,12,18]:
      pass
     assert all(t[0]==0 for t in f)
     from series import matrixsolve
     cols=[[t[1]-w[1] for t,w in zip(ev({**U,k:U[k]+q}),f)] for k in [7,10,12,18]]
     for skip in range(5):
      try:
       m=matrixsolve([row for i,row in enumerate(zip(*cols)) if i!=skip],[-t[1] for i,t in enumerate(f) if i!=skip])
      except StopIteration:continue
      assert sum(a*b[skip] for a,b in zip(m,cols))+f[skip][1]!=0
      break
     else:raise AssertionError()
if __name__=='__main__':run()
