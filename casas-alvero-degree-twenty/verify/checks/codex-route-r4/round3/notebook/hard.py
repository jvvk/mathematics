from base import *
def Epoly(p,I,upper):
 b={i:{(): (-1)**(20-i)} for i in range(p,21)}
 E=Counter()
 for k in range(p-1,7,-1):
  a=Counter()
  for j in range(k+1,21):
   for m,c in b[j].items():
    for d in range(j-k+1) if k in upper else [0] if k in I else [j-k]:
     if d+len(m)<=6:a[(k,)*d+m]-=C(20-k,j-k)*C(j-k,d)*c
  b[k]=a
  for m,c in a.items():E[m]+=C(20,k)//p*c
 E[()]+=sum(C(20,i)*(-1)**(20-i) for i in range(p,21))//p
 return E
def collect(E,links={},zeros=[]):
 D=Counter()
 for m,c in E.items():
  if not set(m).intersection(zeros):D[tuple(sorted(links.get(i,i) for i in m))]+=c
 return D
if __name__=='__main__':
 for p,I,upper,links in [(17,[12,13,14,16],[12,13,16],{15:11}),(19,Js[11],[],{16:11}),(19,Js[12],[],{14:11,18:11})]:
  E=Epoly(p,I,upper)
  print(p,I,E[()]//p%p)
  for d in range(1,5):print(d,{m:c%p for m,c in collect(E,links).items() if len(m)==d and c%p})
