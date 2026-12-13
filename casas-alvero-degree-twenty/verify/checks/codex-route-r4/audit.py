from ratios17 import *
from p17m7 import Epoly
def run():
 assert [(C(20,i)//17-C(13,i-7)*(C(20,7)//17))%289 for i in [10,11,12]]==[272,152,188]
 assert pow(-pow(9,-1,17),3,17)!=1 and pow(-5*pow(3,-1,17),7,17)!=1
 assert pow(4,10,17)!=1
 for I,d,b in table(Js[13]):
  U=[k for k in I if k not in Js[13]]
  L=Epoly(17,I,U)
  terms={m[0]:c%17 for m,c in L.items() if len(m)==1 and c%17 and m[0] not in U}
  if I[0]==7 and 8 not in I:
   assert terms=={8:12,11:3} and L[(10,10)]%17==11
  elif I[0]==7:assert terms=={14:12}
  elif I[0]==10:assert terms=={9:9,11:3,14:5} and L[(10,)]%17==2
  else:assert terms=={10:15,14:2}
 F=fq_default_ctx(17,2,'a');P=fq_default_poly_ctx(F);x=P.gen()
 for u,e in (x*x+4*x-2).roots():
  f=val(form([1,u,2*u,2*u,u]),x)
  assert f(0)!=0 and f.is_squarefree()
 for l in patterns17():
  d,dbl=info(l)
  assert (l[-1] in dbl)==(d!=0 or l[1:3] in ([-6,-6],[-2,-2]))
  if l[1:]==[-7,-2,-2,-2]:assert 10 in [a%17 for a in dbl]
  if l[1:]==[1,-2,-2,-2]:assert 1 not in dbl
 E=collect(Epoly(17,[12,13,14,16],[16]),{15:11})
 for i in [9,10,11]:
  assert sum(c*m.count(i) for m,c in E.items() if len(m)==3 and 16 not in m)%17==0
 for i in [3,4,10]:
  L=Epoly(19,Js[i],[])
  assert {m[0]:c%19 for m,c in L.items() if len(m)==1 and c%19}=={3:{10:15,12:3,15:18,17:2},4:{10:1,13:2,18:16},10:{10:9,14:3,18:7}}[i]
  if i==3:continue
  A=collect(L,{(13 if i==4 else 14):10,18:10})
  q={m:c%19 for m,c in A.items() if len(m)==2 and c%19}
  expected=Counter()
  for k,a in ([(9,5),(12,10),(17,-2)] if i==4 else [(9,7),(13,12)]):
   expected[k,k]+=a;expected[min(k,10),max(k,10)]-=2*a;expected[10,10]+=a
  assert q=={m:c%19 for m,c in expected.items() if c%19}
 for i in [2,12,13]:print(i,Counter(min(t) for t,_,_ in table(Js[i])))
if __name__=='__main__':run()
