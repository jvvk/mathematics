from probe import *
def deep(J):
 I=[7,8,9,10,11,12,14,16];U=[k for k in I if k not in J]
 def f(y):
  b={20:1,19:-1,18:1,17:-1}
  for k in range(16,6,-1):
   b[k]=-sum(C(20-k,i-k)*b[i]*(1+17*y.get(k,0))**(i-k) for i in range(k+1,21)) if k in I else 0
  return [sum(C(20,i)*C(i,j)*b[i] for i in b) for j in range(4)]
 base=f({})
 print(J,U,base)
 assert base[0]%289==base[1]%289==base[2]%17==0 and base[3]%17==1
 ab=[base[i]//289%17 for i in range(2)]
 A={k:[(v-w)//289%17 for v,w in zip(f({k:1})[:2],base)] for k in U}
 print(ab,A,base[2]//17%17)
 assert [k for k in A if A[k][0]]==[12]
 u=-ab[0]*pow(A[12][0],-1,17)%17;v=(-u-base[2]//17)%17
 for z in product([u,v],repeat=len(U)):
  y=dict(zip(U,z))
  if y[12]!=u:continue
  if (ab[1]+sum(y[k]*A[k][1] for k in U)-u*v)%17==0:raise AssertionError(y)
if __name__=='__main__':deep(Js[11]);deep(Js[2])
