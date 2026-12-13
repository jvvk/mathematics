from base import *
from explorelib import *
for i in [14,15]:
 J=Js[i]
 for c,t in labels():
  if all(t[k-8]==c for k in J) and (t[1]==t[9] or t[0]==t[1]==t[4]):print(i,c,t)
