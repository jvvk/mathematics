from jets import *
from explorelib import labels
S=list(labels())
for i,J in enumerate(Js):
 if not 10<=min(J)<=12: continue
 r=min(J);h,e,V,f=jet(i)
 rows=[(c,t) for c,t in S if all(t[k-8]==c for k in J) and all(t[k-8]==t[r-9] for k in V)]
 print(i,len(rows),[''.join('-0+'[j+1] for j in sorted(set(a))) for a in zip(*(t for c,t in rows))])
