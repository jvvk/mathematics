from probe import *
for i in (2,11,12,14):
 for I,d,a in table(Js[i]):
  print(i,I,a,d,(-d*pow(4*a,-1,17))%17)
