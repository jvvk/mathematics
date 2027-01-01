from explore import *
for t in [19.5,20,20.5,21,21.5,21.8,22]:
 us=[0,t+90]+list(np.arange(230,242,.25))+[225+t/2]
 z=lp(t,t,180,t,180,sorted(set(us)),True,"weights")
 print(t,[(u,round(float(v),6)) for u,v in zip(sorted(set(us)),z[:len(z)//2]+z[len(z)//2:-1]) if v>1.e-5])
