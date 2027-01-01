from mom2 import *
def trial(k,d=0,n=12):
 h=data(k,.06,n)
 x,y,R,F,W,w,a,b,s=[h[i] for i in 'x y R F W w a b s'.split()]
 U=np.r_[0,0,np.ones(len(w))]
 V=np.r_[0,0,w]
 rows=[(x,y),R,F]
 for i in range(len(w)):
    e=w[i]+.5*.06/n
    X=R[0]+np.r_[0,0,np.where(w>e,b+a*w,0)+s*np.where(-w>e,b-a*w,0)]
    Y=R[1]-np.r_[0,0,np.where(w>e,a-b*w,0)+s*np.where(-w>e,a+b*w,0)]
    rows.append((X,Y))
 rows=np.array(rows)
 A=rows[:,0,:]*.5+rows[:,1,:]*.866
 B=np.ones(len(A));B[0]+=d
 limits=B.copy()
 for it in range(50):
    z=linprog(-W,A,B,options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
    rr=rows@z.x;mag=np.linalg.norm(rr,axis=1)
    idx=mag>limits+1.e-10
    if not idx.any():break
    A=np.vstack([A,(rows[idx]*(rr[idx]/mag[idx,None])[:,:,None]).sum(axis=1)])
    B=np.r_[B,limits[idx]]
 return -z.fun,z.x
if __name__=='__main__':
 for k in [.36315,.365,.3673,.369,.37151]:
    w=trial(k)[0]
    print(k,w,[(d,round((trial(k,d)[0]-w)/d,6)) for d in [-.005,-.002,-.001,.001,.002,.005]])

