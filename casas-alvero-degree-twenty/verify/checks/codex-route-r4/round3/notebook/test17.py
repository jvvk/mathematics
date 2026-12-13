from math import comb as C
from itertools import product
from ast import literal_eval
for l in open("rerun8.out"):
 if not l.startswith("("):continue
 J=literal_eval(l)
 if not {17,18}<=set(J):continue
 for m in [8,7,6]:
  rows=[]
  for t in product(*[[1] if i in J else [0,1] for i in range(m,17)]):
   b={20:1,19:-1,18:1,17:-1}
   for i in range(16,m-1,-1):
    b[i]=-sum(C(20-i,j-i)*b[j]*t[i-m]**(j-i) for j in range(i+1,21))
   if sum(C(20,i)*b[i] for i in b)%289==0:rows.append(t)
  print(J,m,len(rows),rows[:3])
