from explore import *
for t in [1,5,10,13,16,18,20,21]:
 us=[0,180,t+180]+[180-i for i in np.arange(50,91,1)]+[180+i for i in np.arange(42,70,1)]
 z=lp(t,t,180,t,180,us,True,'weights')
 print(t,z[:-1].sum(),[(int(u),round(float(w),6)) for u,w in zip(us,z[:len(us)]+z[len(us):-1]) if w>1e-6],flush=True)
