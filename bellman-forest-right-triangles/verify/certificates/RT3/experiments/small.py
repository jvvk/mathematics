from explore import *
for t in [1,3,5,8,10,13,15,17,19,21,23]:
 us=[0,180,t,t+180,t+90]+list(range(50,84))+list(range(100,131))+list(range(218,253))+list(range(280,309,2))
 print(t)
 lp(t,t,180,t,180,sorted(set(us)),False,True)
