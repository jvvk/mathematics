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
   return [V(W[j]).truncate(2) for j in range(1,4)]+[(sum(b*sum(t**i*v**(k-1-i) for i in range(k)) for k,b in enumerate(h) if k)).truncate(2)]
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

   if w==9:continue
   assert v[3][0]==14 if w==0 else v[3][0]==0
   for j in ([0] if w==0 else [2,3]):
    mat=list(zip(*cols))
    # w0 force W8=W9, W10 from E; all others W8=W10 or W14
    mat.append([F.one() if i==0 else -F.one() if i==(j or 1) else F.zero() for i in range(4)])
    mat.append([F.zero(),F.zero(),F(-2),F(2)])
    g=[-c[1] for c in A]+[F.zero(),-7*(Y[2]-w)**2]
    for ii in combinations(range(6),4):
     try:a=matrixsolve([mat[i] for i in ii],[g[i] for i in ii])
     except:continue
     assert any(sum(c*b for c,b in zip(l,a))!=k for l,k in zip(mat,g))
     break
    else:raise AssertionError
if __name__=='__main__':run()
