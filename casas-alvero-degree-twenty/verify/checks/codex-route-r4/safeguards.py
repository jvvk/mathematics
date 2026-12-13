from ratios17 import *
from p17m7 import Epoly
def boundary(S):
 F=fq_default_ctx(19,3,'a');x=fq_default_poly_ctx(F).gen()
 h=15+16*x+2*x**3+5*x**4
 R=[F.zero()]+[a for a,e in h.roots()]
 assert [(a,b) for a,b in product(R,repeat=2) if 15-14*b+112*a*b-56*a*a==0]==[(1,1)]
 assert not any(t[0]==t[1]==t[3]==t[5]==t[6] and t[2]==0 for t in S[4])
 for i in [4,10]:
  E=Epoly(19,Js[i],[])
  a,b=[c for (j,),c in [(m,c) for m,c in E.items() if len(m)==1 and m[0]!=10 and c%19]]
  assert (a**8-b**8)%19
 for n,c in [(11,209),(12,2),(13,2),(14,15)]:
  B={n:1}
  for k in range(10,6,-1):
   B[k]=-sum(C(20-k,j-k)*B[j] for j in B) if k!=9 else 0
  assert sum(C(20,k)//19*B[k] for k in B)%(361 if n==11 else 19)==c
def extra():
 assert [I for I,d,b in table(Js[12]) if min(I)!=7]==[[12,13,14,16]]
 assert [d for I,d,b in table(Js[12]) if min(I)!=7]==[6]
 E=Epoly(17,[12,13,14,16],[16])
 assert E[()]//17%17==12
 assert {m:c%17 for m,c in E.items() if len(m)==1 and c%17}=={(11,):6,(15,):11}
 A=collect(E,{15:11})
 def ev(m,k):
  return sum(c*prod((k if i==10 else 1) for i in a) for a,c in A.items() if len(a)==m and 16 not in a)%17
 assert all(ev(3,k)==0 for k in [1]) and ev(4,1)==0
 assert sum(c*a.count(10) for a,c in A.items() if len(a)==3 and 16 not in a)%17==0
 for y,ids,base,du,dq in [([0,0,0,1,-3],[3,4],[16,3],[15,16],[8,3]),([1,-6,0,-6,0],[0,1],None,None,None)]:
  def ev2(h,q):
   t=[z+int(z==y[ids[-1]])*h for z in y]
   return [val(form(t,q),t[i]) for i in ids]
  v=ev2(0,0)
  a=[c//17%17 for c in v];b=[(c-d)//17%17 for c,d in zip(ev2(17,0),v)];c=[z%17 for z in ev2(0,1)]
  if base:assert (a,b,c)==(base,du,dq)
  else:assert nmod_mat([b,a],17).det()!=0 and nmod_mat([b,c],17).det()==0
if __name__=='__main__':
 from seek11 import sv
 extra();boundary(sv())
