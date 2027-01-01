from explore import *
for t in [18,19,20,21,22,23,24,25]:
 us=[0,t+90,t+180]+list(np.arange(205,245,.5))+list(np.arange(80,90,.5)+t)
 z=lp(t,t,180,t,180,us,False,"weights")
 print(t,[(round(float(u),2),round(float(v),4)) for u,v in zip(us,z[:-1]) if v>1e-5])
