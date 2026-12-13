from tri import *
from math import lcm
for F,y,T,e in data():
 if F.degree()>2:continue
 print(y,T.degree(),e,F.degree()*lcm(*(g.degree() for g,k in T.factor()[1])),[a for a,k in T.roots() if k>1])
