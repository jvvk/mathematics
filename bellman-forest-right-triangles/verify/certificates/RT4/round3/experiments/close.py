from explore import *
for t in [19.45,19.5,19.65,19.8,19.95,20,20.1,20.2,20.3,20.4,20.5,20.6,20.7,20.8,20.9]:
 us=[0,t+90]+list(225+t/2+np.arange(-50,51)*.1)
 z=lp(t,t,180,t,180,us,True,'weights')
 a=(z[:len(us)]+z[len(us):-1])/(np.sin(np.radians(2*t)))
 print(t,[(round(float(u-225-t/2),1),round(float(np.degrees(v)),3)) for u,v in zip(us[2:],a[2:]) if v>1.e-5],flush=True)
