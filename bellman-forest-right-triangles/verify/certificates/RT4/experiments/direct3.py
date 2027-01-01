from survey import *
for t in [19.2,19.5,20,20.5,21,22,23,24,25,26,26.8,27.05]:
 us=[0,180+t,t+90]+list(np.arange(210,242,.25))+list(np.arange(79,90,.25)+t)
 z=lp(t,t,180,t,180,us,False,'weights')
 print(t,' '.join('%g:%d'%(i,round(10000*x)) for i,x in zip(us,z) if x>1.e-5),flush=True)
