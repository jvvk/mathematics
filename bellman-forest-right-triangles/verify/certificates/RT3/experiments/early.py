from explore import *
for t in [1,3,5,8,10,13,16,19,22]:
 us=[0,180,t,t+180,90+t,270+t]+list(range(100,131,3))+list(range(230,271,4))
 for b in [True,False]:
    print(t,b,[round(lp(t,l,h,L,H,us,b),7) for l,h,L,H in [(0,t,0,t),(0,t,t,180),(t,180,0,t),(t,180,t,180)]],flush=True)
