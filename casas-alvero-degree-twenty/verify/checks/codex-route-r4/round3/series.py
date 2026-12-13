from math import comb as C
from itertools import product
def matrixsolve(A,b):
 n=len(b)
 M=[list(row)+[c] for row,c in zip(A,b)]
 for i in range(n):
  j=next(k for k in range(i,n) if M[k][i]!=0)
  M[i],M[j]=M[j],M[i]
  M[i]=[a/M[i][i] for a in M[i]]
  for j in range(n):
   if j!=i:M[j]=[a-M[j][i]*b for a,b in zip(M[j],M[i])]
 return [row[-1] for row in M]
def series(J,Y,P,d,D,verbose=False):
 r=min(J);F=P.base_field();X=P.gen();zero=P.zero();one=P.one()
 # all assigned labels, including any new ones in degree d+1
 low=Y[8]==0
 mult=low or (r==11 and Y[9]==1 and Y[10]==18)
 split=r==10 and Y[9]==9
 special=0 if low else 1 if split else -1
 e=2 if mult else 1
 n=e*(d+1)+1
 assert n<=e*(19-r)
 missing={k for m,c in D.items() if c%19 and len(m)<=(n-1)//e for k in m if k not in Y}
 assert not missing,missing
 def tr(a):return a.truncate(n)
 def constant(a):return P([a])
 for vals in product(*[([1,2] if i!=8 else [1]) if z==1 and split else ([1] if i==8 else [0,1,2]) if z==0 and low else [0] for i,z in Y.items()]):
  tag=dict(zip(Y,vals))
  pivot=9 if low else 8
  active=[k for k,z in Y.items() if k!=pivot and (z!=0 or tag[k]) and not (split and tag[k]==1)]
  def compute(params):
   q=params[10] if mult else X
   def qp(d):return q.pow_trunc(d,n) if d else one
   Z={i:params.get(i,constant(a)) for i,a in Y.items()}
   if mult:Z[10]=constant(Y[10])+X
   b={20:one,19:-one}
   for k in range(18,7,-1):
    # b[k] scaled down by q^max(0,r-k)
    b[k]=-sum(C(20-k,j-k)*tr(b[j]*Z.get(k,zero).pow_trunc(j-k,n)*qp(max(j-r,0)-max(k-r,0))) if k not in J else C(20-k,j-k)*b[j] for j in range(k+1,21))
   A=[tr(C(20,k)//19*b[k]*qp(max(0,k-r))) for k in range(8,19)]
   G=[tr((20-q)*a) for a in A]+[tr(-20*sum(A)),tr(q*sum(A))]
   def ev(g,x):
    val=zero
    for a in reversed(g):val=tr(val*x)+a
    return val
   def div(g,x):
    out=[g[-1]]
    for a in g[-2:0:-1]:out.append(tr(out[-1]*x)+a)
    return out[::-1]
   eq=[]
   for i in active:
    if low and i==8:
     # G(W)/W with b8/W formed before evaluation
     a=-sum(C(12,j-8)*tr(b[j]*(Z[8]**(j-9) if j>9 else one)*qp(max(j-r,0))) for j in range(9,21))
     eq.append(tr((20-q)*(C(20,8)//19)*a)+ev(G[1:],Z[8]))
    elif low and tag[i]==1:eq.append(Z[i]-Z[8])
    elif tag[i]==2:eq.append(ev(div(G,Z[pivot] if split else Z[8]),Z[i]))
    else:eq.append(ev(G,Z[i]))
   err=tr(-one+sum(C(20,i)//19*tr(b[i]*qp(max(0,r-i))) for i in range(8,19)))
   if r==12 and Y[10]==11:
    orig=eq[active.index(11)]
    eq[active.index(11)]=err//X
    err=orig
   return eq,err
  sol={i:zero if mult and i==10 else constant(Y[i]) for i in active}
  eq,err=compute(sol)
  assert all(x[0]==0 for x in eq)
  cols=[[a[1]-b[1] for a,b in zip(compute({**sol,i:sol[i]+X})[0],eq)] for i in active]
  jac=list(zip(*cols))
  
  for step in range(1,n-(r==12 and Y[10]==11)):
   diff=matrixsolve(jac,[-x[step] for x in eq])
   for i,x in zip(active,diff):sol[i]+=x*X**step
   eq,err=compute(sol)
   assert all(not a.truncate(step+1) for a in eq)
  if mult:assert sol[10][1]==0 and sol[10][2]!=0
  if err.truncate(n-(r==12 and Y[10]==11))==0:yield tag,sol
