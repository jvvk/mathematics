from probe import *
from ratios17 import *
S=list(labels(7))
for i in [2,12]:
 J=Js[i]
 V=[t for c,t in S if any(t[:3]) and all(t[k-7]==c for k in J)]
 print(i,len(V))
 for y in patterns17():
  d,dbl=info(y)
  if y[3]!=y[4]:continue
  for l in parts(y+[y[-1]],dbl):
   if l[3]==l[5] or l[4]!=l[5]:continue
   def ok(t):
    a=[*t[:5],t[8]]
    return all(a[j]==a[k] and ((y[j] if j<5 else 1) or a[j]==0) for j,k in enumerate(l))
   print(y,l,len([t for t in V if ok(t)]))
