from first17 import *
from series import matrixsolve
def lift(F,P,I,Y,dbl,trace=False):
 x=P.gen();r=min(I)
 new=sorted(set(range(7,17))-set(I)-set(Y))
 assert r!=8 or not new
 assert not dbl or dbl==[1]
 print('lift',I,Y,new)
 for values in product( [F.zero()]+[a for a,e in ((x**10-1) if r==7 else H(x,Y[8])).roots()] if r!=8 else [],repeat=len(new)):
  A={**Y,**dict(zip(new,values))}
  pivot=next(k for k,v in A.items() if v==1)
  L=[i for i,a in A.items() if i!=pivot and a!=0]
  for sep in product([0,1],repeat=sum(A[i] in dbl for i in L)):
   split=dict(zip([i for i in L if A[i] in dbl],sep))
   def ev(Z):
    b={20:1,19:-1,18:1,17:-1}
    for i in range(16,6,-1):
     b[i]=-sum(C(20-i,k-i)*b[k]*(1 if i in I else Z[i]**(k-i)*x**(max(k-r,0)-max(i-r,0))) for k in b)
    c=[C(20,i)//17*b[i]*x**max(i-r,0) for i in range(7,17)]
    def G(z,div=False):
     def t(k):return z**k if not div else sum(z**i for i in range(k))
     return (sum(a*t(i) for i,a in enumerate(c))*(1-x)**3-sum(c)*sum(C(3,i)*(-x)**i*t(i+10) for i in range(4))).truncate(5)
    eq=[G(Z[i],split.get(i,0)) if split.get(i,1) else Z[i]-1 for i in L]
    E=sum(a*x**max(r-k,0) for k,a in [(j,C(20,j)//17*b[j]) for j in range(7,17)])+sum(C(20,k)*(-1)**(20-k) for k in range(17,21))//17
    return eq,E.truncate(5)
   Z={k:P([a]) for k,a in A.items()}
   g,e=ev(Z)
   assert all(a[0]==0 for a in g)
   cols=[[a[1]-b[1] for a,b in zip(ev({**Z,k:Z[k]+x})[0],g)] for k in L]
   for l in range(1,4):
    W=matrixsolve(list(zip(*cols)),[-a[l] for a in g])
    for i,w in zip(L,W):Z[i]+=w*x**l
    g,e=ev(Z);assert all(a.truncate(l+1)==0 for a in g)
    if e[l+1]!=0:break
   if trace:print(values,sep,l+1,e)
   assert 2*(l+1)<17-r and e[l+1]!=0
