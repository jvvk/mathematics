import numpy as np
from scipy.optimize import linprog
def lp(t,l,h,L=0,H=180,us=None,n=180):
 if us is None:us=np.unique(np.r_[np.arange(0,360,5),t,t+180,90+t,270+t])
 R=np.radians(t)
 s,c=np.sin(R),np.cos(R)
 f={}
 for i,u in enumerate(us):
    for a,w in [(t-u,1/s),(-90+t-u,1/c),(180-u,1/(s*c))]:
        a=round((a+180)%360-180,8)
        if a:f.setdefault(a,np.zeros(len(us)+1,complex))[i]+=w*np.exp(-1j*np.radians(a))
 f[-180][-1]+=1
 f[180]=np.zeros(len(us)+1,complex)
 f[180][-1]=-1
 rows=[]
 for j,lo,hi in [(1,l,h),(-1,L,H)]:
    d=sorted(j*a for a in f if j*a>0)
    m=np.cumsum([np.zeros(len(us)+1)]+[f[j*a] for a in d],axis=0)
    for i,a in enumerate(d):
        if a>lo:rows.extend(m[i+1:-1]-m[i])
        if not i or d[i-1]<hi:rows.append(m[-1]-m[i])
 rows=np.unique(np.array(rows),axis=0)
 m=np.exp(2j*np.pi*np.arange(n)/n)
 limits=[(0,None)]*len(us)+[(None,None)]
 goal=np.r_[-np.ones(len(us)),0]
 for it in range(25):
    A=(m[:,None,None]*rows[None,:,:]).real.reshape(-1,len(us)+1) if it==0 else np.vstack([A,(rows*np.exp(-1j*np.angle(rows@z.x))[:,None]).real])
    z=linprog(goal,A,np.ones(len(A)),bounds=limits)
    if np.max(abs(rows@z.x))<1+1e-7:break
 return round(-z.fun,8),[(float(i),round(float(v),6)) for i,v in zip(list(us)+[-1],z.x) if abs(v)>1e-6]
if __name__=='__main__':
 for t in [34,35,36,37,38]:
    for l,h in [(1,t),(t,180)]:
        print(t,l,lp(t,l,h,n=20))
