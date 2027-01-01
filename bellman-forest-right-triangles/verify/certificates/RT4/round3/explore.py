import numpy as np
from scipy.optimize import linprog
def lp(t,l,h,L=0,H=180,us=None,both=False,detail=False):
 if us is None:us=np.unique(np.r_[np.arange(0,360,10),t,t+180,90+t,270+t])
 s,c=np.sin(np.radians(t)),np.cos(np.radians(t))
 f={}
 tests=[(sign,u) for sign in ([1,-1] if both else [1]) for u in us]
 for i,(sign,u) in enumerate(tests):
    for a,w in [(t-u,1/s),(-90+t-u,1/c),(180-u,1/(s*c))]:
        a=round((sign*a+180)%360-180,8);a=-180 if a==180 else a
        if a:f.setdefault(a,np.zeros(len(tests)+1,complex))[i]+=w*np.exp(-1j*np.radians(a))
 f[-180][-1]+=1
 f[180]=np.zeros(len(tests)+1,complex)
 f[180][-1]=-1
 rows=[];names=[]
 for j,lo,hi in [(1,l,h),(-1,L,H)]:
    d=sorted(j*a for a in f if j*a>0)
    m=np.cumsum([np.zeros(len(tests)+1)]+[f[j*a] for a in d],axis=0)
    for i,a in enumerate(d):
        if a>lo+1e-6:
            rows.extend(m[i+1:-1]-m[i])
            names.extend([(j,a,b) for b in d[i:-1]])
        if not i or d[i-1]<hi-1e-6:
            rows.append(m[-1]-m[i])
            names.append((j,a,d[-1]))
 rows=np.array(rows)
 limits=[(0,None)]*len(tests)+[(None,None)]
 goal=np.r_[-np.ones(len(tests)),0]
 A=np.eye(len(goal))
 for it in range(100):
    z=linprog(goal,A,np.ones(len(A)),bounds=limits,options={'primal_feasibility_tolerance':1e-9})
    vec=rows@z.x
    active=np.argsort(-abs(vec))[:60];active=active[abs(vec[active])>1+1e-8]
    if not len(active):break
    A=np.vstack([A,(rows[active]*np.exp(-1j*np.angle(vec[active]))[:,None]).real])
 if detail==True:
    print(round(-z.fun,8),[(i,round(float(v),6)) for i,v in zip(tests+[-1],z.x) if abs(v)>1e-6])
    print(sorted(set((j,round(float(np.angle(vec[i],deg=True))%180,2)) for i,(j,a,b) in enumerate(names) if abs(vec[i])>1-1e-6)))
 return z.x if detail=="weights" else -z.fun
if __name__=='__main__':
 for t in [22,25,28,29,29.4,30,31,32,33,34,35,39,42,44]:
    us=np.unique(np.r_[0,t,t/2,t+90,180,180+t,180+t/2,270+t])
    for both in [False,True]:
        cut=[0,t/2,t,90-t,90,90+t,180-t,180]
        a=np.array([[lp(t,l,h,L,H,us,both) for L,H in zip(cut,cut[1:])] for l,h in zip(cut,cut[1:])])
        print(t,both,round(a.min(),7),np.argwhere(a<a.min()+1e-5).tolist(),flush=True)
        if t in [28,32,42]:print(a.round(5))
