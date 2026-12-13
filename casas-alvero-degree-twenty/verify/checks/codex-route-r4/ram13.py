from probe import *
from flint import *
from series import matrixsolve
def run():
 F=fq_default_ctx(17,2,'a');P=fq_default_poly_ctx(F);x=P.gen()
 T=x**3+4*x**2+8*x-3
 print(T.factor())
 for w in [F.zero()]+[a for a,e in T.roots()]:
  Y=[F.one(),7*w**4-8*w**3-3*w*w-2*w+6,-4*w*w-2*w+6,w,w]
  def ev(W,q):
   b={11:1,12:q*R}
   for j in range(10,6,-1):
    b[j]=-sum(C(20-j,i-j)*b[i]*W[j-7]**(i-j) for i in b)
   c=[C(20,k)//17*b[k] for k in range(7,13)]
   def a(z):return sum(t*z**i for i,t in enumerate(c))
   h=c+[0]*4+[-a(1),3*q*a(1)]
   h[10]-=3*q*a(1)
   def V(z):return sum(t*z**i for i,t in enumerate(h))
   v=W[3];t=W[4]
   return [V(W[j]).truncate(4) for j in range(1,4)]+[(sum(b*sum(t**i*v**(k-1-i) for i in range(k)) for k,b in enumerate(h) if k)).truncate(4)]
  b={20:1,19:-1,18:1,17:-1}
  for i in range(16,10,-1):b[i]=-sum(C(20-i,k-i)*b[k] for k in b) if i!=14 else 0
  R=b[12]*pow(b[11],-1,17)%17
  print('row',Y,R)
  W=[P([a]) for a in Y]
  for zero in [1] if w==0 else [0]:
   v=ev(W,x)
   print('res',v)
   if zero:
    def ev2(W,q):return ev(W,q)[:3]+[W[4]]
   else:ev2=ev
   A=ev2(W,x)
   assert all(c[0]==0 for c in A)
   cols=[[c[1]-d[1] for c,d in zip(ev2([z+(x if j==i else 0) for i,z in enumerate(W)],x),A)] for j in range(1,5)]


   if w!=9:continue
   for k in [3,4]:
    def eqn(B):
     v,t,q=B
     Z=[W[0],None,v,9+x,t]
     Z[1]=Z[k]
     return ev(Z,q)[1:]+[2*(t-9-x)+7*q*(v-9-x)**2]
    a=[W[2],W[4],P.zero()]
    M=eqn(a)
    cols=[[u[1]-v[1] for u,v in zip(eqn([a[i]+(x if i==j else 0) for i in range(3)]),M)] for j in range(3)]
    for sub in combinations(range(4),3):
     a=[W[2],W[4],P.zero()]
     try:
      for l in [1,2,3]:
       mat=[list(zip(*cols))[i] for i in sub]
       d=matrixsolve(mat,[-eqn(a)[i][l] for i in sub])
       a=[z+u*x**l for z,u in zip(a,d)]
     except:continue
     assert sub==(0,1,2) and a[2][1]==0 and a[2][2] in (10,11) and eqn(a)[3][2]!=0
     break
    else:raise AssertionError
if __name__=='__main__':run()
