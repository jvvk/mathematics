from probe import *
for i in (3,4,10):
 J=Js[i];b={11:0}
 def h(n):
  b={n:1}
  for k in range(10,6,-1):
   b[k]=-sum(C(20-k,j-k)*b[j] for j in b) if k!=9 else 0
  return sum(C(20,k)//19*b[k] for k in b)
 print(i,h(11)%361,[h(n)%19 for n in range(12,19)])
