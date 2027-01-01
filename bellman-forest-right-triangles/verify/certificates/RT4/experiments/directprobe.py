from survey import *
for t in [13.2,14,15,16,17,18,18.8]:
 us=[0,180+t,90+t]+list(np.arange(218,249,.5))+list(np.arange(111,145,.5))+list(np.arange(68,85,.5))
 z=lp(t,t,180,t,180,us,False,'weights')
 print(t,' '.join('%g:%d'%(i,round(1000*x)) for i,x in zip(us,z) if x>1.e-4),flush=True)
