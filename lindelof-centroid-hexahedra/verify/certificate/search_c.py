import numpy as np
from scipy.optimize import least_squares
def cval(par,details=False):
    c,z1,y1,z4,y4=par
    s=(1-c*c)**.5
    def pair(z,t,sign):
        w=(1-z*z)**.5
        Y=w*np.sin(t)
        X=sign*w*np.cos(t)
        a=1+c*z+s*Y
        b=1+c*z-s*Y
        D=4*(1+c*c+2*c*z)-3*a*b
        r=1+2*(a+b-3*a*b)/D
        j=r-4*s*s/D
        Z=r*z+2*c*(a+b)/D
        return [X,Y,z],[X*r,Y*j,Z]
    L,A=pair(z1,y1,-1)
    R,B=pair(z4,y4,1)
    N=np.array([[0,-s,-c],[0,s,-c],L,A,B,R])
    fs=np.array([[0,1,2],[0,2,3],[0,3,4],[0,4,5],[0,1,5],[1,2,3],[1,3,4],[1,4,5]])
    V=np.linalg.solve(N[fs],np.ones((8,3,1)))[:,:,0]
    def defect(face,i):
        U,W,Q,D=V[face]
        C=np.cross(W-U,Q-U)@N[i]
        E=np.cross(Q-U,D-U)@N[i]
        return ((U+Q+(C*W+E*D)/(C+E))/3-N[i])
    if details:
        print("normals",N.round(5),"vertices",V.round(5),"max violation",(V@N.T-1).max())
    return np.r_[defect([1,2,6,5],3),defect([2,3,7,6],4),defect5(V,N,0),defect5(V,N,1)]
def defect5(V,N,i):
    v=V[[0,1,2,3,4] if i==0 else [0,5,6,7,4]]
    w=np.roll(v,1,axis=0)
    a=np.cross(v,w)@N[i]
    return (a@(v+w))/(3*a.sum())-2*N[i]/3
if __name__=="__main__":
    gen=np.random.default_rng(113)
    sol={}
    for i in range(35):
        p=gen.uniform([.4,-.6,-.3,-.6,-.3],[.85,.05,.3,.05,.3])
        r=least_squares(cval,p,bounds=([.03,-.99,-1.5,-.99,-1.5],[.99,.99,1.5,.99,1.5]),max_nfev=100,gtol=1e-11)
        if np.linalg.norm(r.fun)<.001: sol[tuple(r.x.round(4))]=r.x
    for p,v in sol.items():
        print(v,np.linalg.norm(cval(v)))
        cval(v,True)
