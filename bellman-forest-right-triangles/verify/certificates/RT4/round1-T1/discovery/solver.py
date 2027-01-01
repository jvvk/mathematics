from dyn import *
def cut(m,detail=False,extra=1,tol=1e-9):
    n=m.shape[1]-extra
    c=np.r_[-np.ones(n),np.zeros(extra)]
    a0=np.concatenate([m.real,-m.real,m.imag,-m.imag])
    idx=np.tile(np.arange(len(m)),4)
    for _ in range(100):
        r=linprog(c,a0,np.ones(len(a0)),bounds=[(0,None)]*n+[(None,None)]*extra,options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
        if not r.success:return 0,None,None
        z=m@r.x
        val=abs(z)
        if val.max()<1+tol:break
        i=np.where(val>1+tol)[0]
        a0=np.vstack((a0,(np.conj(z[i,None])*m[i]/val[i,None]).real))
        idx=np.r_[idx,i]
    return -r.fun*R/val.max(),r.x,np.bincount(idx,-r.ineqlin.marginals,minlength=len(m))
def show(x,y=None,g=30,add=()):
 m,a,info=dyn(x,y,g,add,True)
 v,w,p=cut(m)
 print(x,y,v)
 print([(i,round(float(t),6)) for i,t in zip(a+['a'],w) if abs(t)>1e-6])
 print([(i,round(float(u),6),round(float(np.angle(s,deg=True)),4)) for i,u,s in zip(info,p,m@w) if u>1e-6])
if __name__=='__main__':
 for x in [.1,2,7,14,25,40,60,90]:show(x)
