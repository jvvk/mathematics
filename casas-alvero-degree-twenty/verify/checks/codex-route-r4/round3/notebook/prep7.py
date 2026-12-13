from initial import *
from explorelib import expansion
from flint import *
from ast import literal_eval
js=[(literal_eval(l[:l.index(')')+1]),int(l.split()[-1])) for l in open('initial.out') if l.startswith('(')]
for i,(J,r) in enumerate(js):
 if r>9 or min(J)!=r:continue
 E=expansion(J,7)
 forms=[{k for m,c in E.items() if c%19 and len(m)==d for k in m} for d in range(1,5)]
 print(i,r,J,list(map(len,forms)),[k for k in range(7,19) if k not in J and k+1 in (*J,19) and k not in forms[0]])
