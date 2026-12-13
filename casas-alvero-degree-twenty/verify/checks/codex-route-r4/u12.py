from probe import *
from p17m7 import table,Epoly
from flint import *
def easy(J,V,trace=False):
 stats=Counter()
 for I,d,unit_b in table(J):
  r=min(I);n=17-r
  if r==12:continue
  assert 17 in J and 18 in J and unit_b and r in (7,8)
  U=[k for k in I if k not in J]
  E=Epoly(17,I,U)
  def H(z):return 1-z**10 if r==7 else 15*z-13*4-(15-13*4)*z**10
  from math import lcm
  z=fmpz_mod_poly_ctx(17).gen()
  f=lcm(*(g.degree() for g,e in H(z).factor()[1]))
  K=fq_default_ctx(17,f,'a');x=fq_default_poly_ctx(K).gen()
  R=[K.zero(),K.one()]+[b for b,e in H(x).roots() if b!=1]
  assert len(R)==11 and H(0)%17
  def rec(Y,sign):
   ren={i:min(j for j,b in Y.items() if a==b) for i,a in Y.items()}
   ren.update({i:min(j for j,b in sign.items() if a==b) for i,a in sign.items()})
   zeros=[i for i,a in Y.items() if a==0]
   if 16 in zeros or 10 in zeros:return
   if not any(all(t[i-7]==0 for i in zeros) and all(t[i-7]==t[j-7] for i,j in ren.items()) for t in V):return
   A={m:c%17 for m,c in collect(E,ren,zeros).items() if c%17}
   def wt(m):return sum(n if i in U else 2 for i in m)
   w=min(map(wt,A),default=99)
   B={m:c for m,c in A.items() if wt(m)==w}
   if w>20 and E[()]%289:return
   if w>=n:
    if w==n and d and all(m[0] in U for m in B) and sum(c*sign[m[0]] for m,c in B.items())%17:return
    if not d:
     assert I==[7,8,9,10,11,12,14,16] and Y=={13:0,15:0}
     from deep import deep
     deep(J);return
    assert n==10 and w<=20 and w%2==0
    ns=sorted({k for m in B for k in m if k not in Y and k not in U})
    for vs in product(R,repeat=len(ns)):
     Z={**Y,**dict(zip(ns,vs))}
     L=[K.zero(),K.zero(),K.zero()]
     for m,c in B.items():
      L[sum(i in U for i in m)]+=c*prod(sign[i] if i in U else Z[i] for i in m)
     if w==20:L[0]+=(E[()]//17)*pow(4*unit_b,-1,17)
     D=-d*pow(4*unit_b,-1,17)
     if (L[0]+D*L[2])**2==D*L[1]**2:raise AssertionError((I,d,w,Z,sign,B,L,D%17))
    return
   new=sorted({k for m in B for k in m if k not in Y})
   opts=[R]*len(new)
   if new and not any(a!=0 for a in Y.values()):opts[0]=R[:2]
   for vec in product(*opts):
    Z={**Y,**dict(zip(new,vec))}
    if sum(c*prod(Z[i] for i in m) for m,c in B.items())!=0:continue
    if new:rec(Z,sign)
    else:raise AssertionError((I,w,Y,sign,B))
  for s in product([1,-1],repeat=max(0,len(U)-1) if d else 0):
   rec({7:K.one()} if r==8 else {},dict(zip(U,(1,)+s)) if d else {})
  stats[r]+=1
 print(stats)
if __name__=='__main__':
 for i in [12]:easy(Js[i],[tuple([0]*12)])
