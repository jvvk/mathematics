from test11 import *
S={i:[[0]*12] for i in (3,4,10)}
for F,y,T,e in data():
 if e>1:seek(*orb(F,y,T),S)
