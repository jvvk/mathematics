from boxes import *
from scipy.optimize import milp,LinearConstraint,Bounds
def small(i,j,k,b):
 m,a,info=box(i,j,k,b,15,labels=True)
 ix=[0,1,2,12,13,14,18,24]
 m=m[:,ix]
 if (i,k)==(0,30):
    w=np.array([1,0,1+R/2,1,0,1-R/2,0,-2])
 else:
    c=np.r_[np.ones(7),0]
    A=np.array([c])
    u=np.array([1.])
    for _ in range(50):
        r=milp(c,integrality=1,bounds=Bounds(np.r_[np.zeros(7),-200],np.r_[np.full(7,200),0]),constraints=LinearConstraint(A,u,np.inf))
        w=r.x.round()
        z=m@w
        val=abs(z)
        viol=np.where(val>pol(15).real*(w@c)-.0001)[0]
        if not len(viol):break
        A=np.vstack((A,pol(15).real*c-(m[viol]*(np.conj(z[viol])/val[viol])[:,None]).real))
        u=np.r_[u,np.full(len(viol),.0001)]
 print(i,k,w, R*sum(w[:-1])/max(abs(m@w)),flush=True)
 for s in range(2):
    vals=abs(m[[x[0]==s for x in info]]@w)**2
    print(round(max(vals),9),pol(15).real**2*sum(w[:-1])**2)
for i,j in [(0,30),(30,180)]:
 for k,b in [(0,15),(15,30),(30,180)]:
    small(i,j,k,b)
