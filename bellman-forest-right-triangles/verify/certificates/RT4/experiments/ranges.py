from verifyover import *
from scipy.optimize import brentq
def slack(k,sig,mode,end):
 v=guess(k,sig,mode)
 Z=run(k,v,sig,mode,True)
 if mode==1:return v[0] if end==0 else sig*(Z['D0'][1]-Z['C0'][1])
 if mode==0:return Z['s']*v[6]-v[0] if end else Z['s']*v[5]-v[0]
 return v[8] if end else v[0]-v[8]
for sig in [1,-1]:
 for m in [1,0,2]:
    for end in [0,1]:
        l,h=([19.42,19.45],[19.81,19.84],[19.84,19.88],[19.94,19.98])[[0,1,2][[1,0,2].index(m)]+end] if sig==1 else ([(20.80,20.84),(20.56,20.59),(20.44,20.48),(20.35,20.4)][[1,0,2].index(m)+end])
        print(sig,m,end,brentq(lambda k:slack(k,sig,m,end),*np.tan(np.radians([l,h])),xtol=1e-14))
