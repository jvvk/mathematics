from study import *
from shape import *
def calc(k):
 t=degrees(atan(k));a,b,d,p,q,A,L,*_=shape(atan(k))
 for l in [0.02,0.035,0.05,0.08]:
    u=t-degrees(l)
    us=[0,180,t,180+t,t/2,180+t/2,t+90,u]
    print(round((lp(t,t-u,t,0,180,us)-L)*1e4,1),end=' ')
 print(round(k,4),round(t,3),round(t-degrees(d),3),flush=True)
if __name__=='__main__':
 for k in np.arange(.58,.701,.005):calc(k)
