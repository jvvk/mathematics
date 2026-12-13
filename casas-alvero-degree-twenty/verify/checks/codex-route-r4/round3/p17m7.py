from initial import *
from flint import fq_default_ctx,fq_default_poly_ctx
def small(J):
 F=fq_default_ctx(17,2,'a');z=fq_default_poly_ctx(F).gen()
 R=[F.zero()]+[a for a,b in (z**3-1).roots()]
 assert len(R)==4
 V=[]
 for t in product(*[[F.zero()] if i in J else R for i in range(7,17)]):
  b={20:F.one(),19:F.zero(),18:F.zero(),17:-F.one()}
  for k in range(16,6,-1):
   b[k]=-sum(C(20-k,i-k)*b[i]*t[k-7]**(i-k) for i in range(k+1,21))
  if sum(C(20,k)//17*b[k] for k in range(7,17))-(C(20,17)-1)//17==0:V.append(t)
 return V

from initial import *
from flint import fq_default_ctx,fq_default_poly_ctx
def table(J):
 for t in product(*[[1] if i in J else [0,1] for i in range(7,17)]):
  b={20:1,19:-1,18:1,17:-1}
  for k in range(16,6,-1):
   b[k]=-sum(C(20-k,j-k)*b[j] for j in range(k+1,21)) if t[k-7] else 0
  if sum(C(20,k)*b[k] for k in b)%289:continue
  I=[k for k in range(7,17) if t[k-7]]
  d=sum(C(20,k)*b[k]*k for k in b)//17%17
  yield I,d,b[min(I)]%17
def Epoly(p,I,upper):
 b={i:{(): (-1)**(20-i)} for i in range(p,21)}
 E=Counter()
 for k in range(p-1,6,-1):
  a=Counter()
  for j in range(k+1,21):
   for m,c in b[j].items():
    for d in range(j-k+1) if k in upper else [0] if k in I else [j-k]:
     if d+len(m)<=10:a[(k,)*d+m]-=C(20-k,j-k)*C(j-k,d)*c
  b[k]=a
  for m,c in a.items():E[m]+=C(20,k)//p*c
 E[()]+=sum(C(20,i)*(-1)**(20-i) for i in range(p,21))//p
 return E
def outer(J,I,V):
 U=[k for k in I if k not in J];W=[k for k in range(7,17) if k not in I]
 E=Epoly(17,I,U)
 r=min(I);n=17-r
 def H(z):
  a=C(20,8)//17;b=C(20,9)//17
  return 1-z**10
 F=fq_default_ctx(17,1,'a');P=fq_default_poly_ctx(F)
 from math import lcm
 fac=H(P.gen()).factor()[1];d=lcm(*(g.degree() for g,e in fac))
 F=fq_default_ctx(17,d,'a');P=fq_default_poly_ctx(F)
 R=[F.zero(),F.one()]+[a for a,e in H(P.gen()).roots() if a!=1]
 assert len(R)==11 and H(P.gen()).degree()==10 and H(0)%17 and H(1)%17==0
 def rec(Y,sign):
  if not any(all(a!=0 or t[i-7]==0 for i,a in Y.items()) and all(a!=b or t[i-7]==t[j-7] for i,a in Y.items() for j,b in Y.items()) and all(a!=b or t[i-7]==t[j-7] for i,a in sign.items() for j,b in sign.items()) for t in V):return
  ren={i:min(j for j,b in Y.items() if a==b) for i,a in Y.items()}
  ren.update({i:min(j for j,b in sign.items() if a==b) for i,a in sign.items()})
  A=collect(E,ren,[i for i,a in Y.items() if a==0])
  A={m:c%17 for m,c in A.items() if c%17}
  def wt(m):return sum(n if i in U else 2 for i in m)
  d=min(map(wt,A),default=99)
  if d>=n:
   assert d>20 and E[()]%289
   return

  B={m:c for m,c in A.items() if wt(m)==d}
  new=sorted({k for m in B for k in m if k not in Y})
  def ev(Z):return sum(c*prod(Z[i] for i in m) for m,c in B.items())
  if not new:
   assert ev(Y)!=0
   return
  opts=[R]*len(new)

  for vec in product(*opts):
   Z={**Y,**dict(zip(new,vec))}
   if ev(Z)==0:rec(Z,sign)
 for signs in product([1,-1],repeat=len(U)-1):
  rec({8:F.one()} if r==9 else {},dict(zip(U,(1,)+signs)))

def calc(Y):
 b={19:-Y[8],20:1}
 for k in range(18,6,-1):b[k]=-sum(C(20-k,i-k)*b[i]*(Y[8] if k in J else Y[k])**(i-k) for i in range(k+1,21))
 E=sum((C(20,k)-(C(3,k-17) if k>=17 else 0))//17*b[k] for k in b)
 return b,E

def more(S):
 global J
 J=(7,12,13,14,17,18)
 V=[t for c,t in S if all(t[k-7]==c for k in J)]
 rows=list(table(J));assert len(rows)==8
 for I,d,a in rows:
  assert d and a and min(I)==7
  outer(J,I,V)
 print('17 unit centroid: excluded',J,'rows',len(rows))
 done=[J]
 for J in [(9,10,11,13,14,16,18),(8,9,10,11,13,14,16,18),(8,10,11,13,14,16,18)]:
  assert not list(table(J))
  V=small(J)
  print('17 unit centroid empty',J,'small',V)
  done.append(J)
  if 9 in J:assert not V
 assert len(V)==3
 F=fq_default_ctx(17,2,'a');P=fq_default_poly_ctx(F);z=P.gen()
 for vec in V:
  t=vec[0]
  assert vec==(t,0,1,0,0,0,0,0,t*t,0)
  Y={7:t+z*0,8:z*0,9:z*0+1,12:z*0,15:z*0+t*t,17:z*0+1}
  b,E=calc(Y)
  if t!=0:
   assert b[7][0]!=0 and t**3==1 and t!=1
   assert calc({**Y,12:z})[1][1]==0
   assert calc({**Y,8:z,7:t+(1-t)*z,15:t*t+(1-t*t)*z})[1][1]!=0
  else:
   assert b[9][0]!=0
   for u,v,w,l in product(range(3),repeat=4):
    assert calc({**Y,7:u*z,8:v*z,12:l*z,15:w*z})[1].truncate(3)==(2*u*u+13*u*v+5*v*v+3*w*w-6*v*w)*z**2
 h,e=scaled(17,9,7,7)
 assert singular(h+gb(e+['a','D']))=='0'
 h=h.replace(',a)',',a,y)')
 src=h+gb(e+['a','subst(H,z,x8)','y*subst(H,z,y)','2+13*x8+5*x8^2+3*y^2-6*x8*y'])
 assert singular(src+'reduce(x8-1,I);reduce(subst(diff(H,z),z,1),I);').splitlines()==['1','0','6']
 print('17 small centroid exceptions excluded')
 return done
