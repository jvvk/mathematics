from explore import *
for t in [33,35,37,39,41,43,44.9]:
 cut=[0,.01,1,2,4,5,6,7,8,10,12,17,22,t,180]
 def sol(i,j):
    u=set([0,180,t,t+180])
    for a in [cut[i],cut[i+1],cut[j],cut[j+1]]:
        if a<t:u.update([180+a,180-a])
    return lp(t,cut[i],cut[i+1],cut[j],cut[j+1],sorted(u),True)
 print(t,sorted((round(sol(i,j),6),i,j) for i in range(14) for j in range(i,14))[:12],flush=True)
