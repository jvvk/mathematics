from explore import *
for t in [5,14,17,20,23]:
 us=[0,180,t+180]+[180-i for i in range(50,91)]+[180+i for i in range(42,70)]
 lp(t,t,180,t,180,us,True,True)
