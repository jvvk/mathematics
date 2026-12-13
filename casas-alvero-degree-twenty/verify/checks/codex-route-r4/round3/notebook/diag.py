from hard import *
for p,I,upper,links in [(17,[12,13,14,16],[12,13,16],{15:11}),(19,Js[12],[],{14:11,18:11})]:
 E=Epoly(p,I,upper)
 for k in [10,9,8]:
  links[k]=11
  D=collect(E,links,upper)
  print(p,k,[(m,c%p) for m,c in D.items() if len(m)<=5 and c%p])
