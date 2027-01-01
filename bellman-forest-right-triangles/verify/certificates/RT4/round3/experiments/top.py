from explore import *
for t in [33,35,38,41,44]:
 cut=[0,1,2,3,4,5,6,7,8,9,10,12,15,20,t,180]
 us=[0,180,t,t+180]+[180+i for i in cut[1:-2]]+[180-i for i in cut[1:-2]]
 def sol(i,j):return lp(t,cut[i],cut[i+1],cut[j],cut[j+1],us,True)
 print(t,[(i,round(sol(i,i),5),round(sol(i,-2),5)) for i in range(15)],flush=True)
