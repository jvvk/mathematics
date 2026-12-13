from seek11 import *
from series import matrixsolve
def check(Y,J,P,dbl,trace=False):
 F=P.base_field();q=P.gen();one=P.one();zero=P.zero()
 # each double label is at slot 10. split off that known root
 assert all(t==Y[10] for t in dbl) and Y[7]==1 and 0 not in dbl
 for bits in product(*[([0,1] if a in dbl and k!=10 else [0]) for k,a in Y.items()]):
  div=dict(zip(Y,bits))
  def link(i):
   if Y[i] in dbl:return 10 if not div[i] else min(k for k in Y if div[k])
   return min(k for k in Y if Y[k]==Y[i])
  # if 1 is a double label and slot 10 differs from 7, label 7 must stay the pivot
  ren={k:link(k) for k in Y}
  ren={k:(7 if r==ren[7] else r) for k,r in ren.items()}
  active=sorted({k for k in ren.values() if k!=7 and Y[k]!=0})
  Z={i:P([Y[i]]) for i in active}
  def calc(Z,n):
   U={k:Z.get(ren[k],P([Y[k]])) for k in Y}
   b={20:one,19:-one}
   for k in range(18,6,-1):
    if k in J:b[k]=-sum(C(20-k,i-k)*b[i] for i in range(k+1,21))
    elif U[k]==0:b[k]=zero
    else:b[k]=-sum(C(20-k,i-k)*(b[i]*U[k]**(i-k)*q**(max(0,i-11)-max(0,k-11))).truncate(n) for i in range(k+1,21) if max(0,i-11)-max(0,k-11)<n)
   A=[(C(20,i)//19*b[i]*q**max(0,i-11)).truncate(n) for i in range(7,19)]
   G=[((20-q)*a).truncate(n) for a in A]+[-20*sum(A),q*sum(A)]
   err=(-one+sum(C(20,i)//19*b[i]*q**max(0,11-i) for i in range(7,19))).truncate(n)
   def ev(i):
    val=zero;t=zero
    if Y[i] in dbl:
     if 1 in dbl:base=one
     elif i!=10:base=U[10]
     else:base=None
    else:base=None
    if base is not None:
     for a in G[:0:-1]:
      t=(t*base+a).truncate(n);val=(val*U[i]+t).truncate(n)
    else:
     for a in G[::-1]:val=(val*U[i]+a).truncate(n)
    return val
   eqs=[ev(i) for i in active]
   if Y[8]==0 and Y[9]==15 and Y[10]==1:
    idx=active.index(9);orig=eqs[idx];eqs[idx]=err//q;err=q*orig
   return eqs,err
  g,err=calc(Z,3)
  assert all(a[0]==0 for a in g) and err.truncate(2)==0
  cols=[[a[1]-b[1] for a,b in zip(calc({**Z,k:Z[k]+q},3)[0],g)] for k in active]
  for l in range(1,7):
   try:delta=matrixsolve(list(zip(*cols)),[-a[l] for a in g])
   except StopIteration:
    raise AssertionError((J,Y,ren))
   for k,a in zip(active,delta):Z[k]+=a*q**l
   g,err=calc(Z,l+2)
   assert all(a.truncate(l+1)==0 for a in g)
   if err!=0:break
  else:raise AssertionError((J,Y,ren))
