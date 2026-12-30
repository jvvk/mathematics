import numpy as np
from scipy.optimize import least_squares
def dval(X, details=False):
    x,y,t,l=X
    v=x**.5
    w=-y*v
    u=t*v
    h=(5+t)*x/(1+x)
    m=h/v-v-u
    k=6*w*w/(1+w*w)
    n=k/w-2*w
    a=((1-t)*h)**.5
    b=l*a
    U,W,N,M=np.array([[u,a,0],[w,b,0],[n,0,k],[m,0,h]])
    # oriented quad
    D=np.cross(W-U,N-U)
    E=np.cross(N-U,M-U)
    G=(U+N+(np.linalg.norm(D)*W+np.linalg.norm(E)*M)/(np.linalg.norm(D)+np.linalg.norm(E)))/3
    O=np.array([0.,0.,1.])
    H=G-O
    B=(v-u)*a*(v+2*u)+(u-w)*(a*(2*u+w)+b*(u+2*w))
    if details: return h,k,m,n,a,b,G
    return np.array([H@(U-O)-1,H@(W-O)-1,H@(N-O)-1,H@(M-O)-1,B/3])
if __name__=='__main__':
    gen=np.random.default_rng(113)
    sol={}
    for i in range(30):
        r=least_squares(dval,gen.uniform([.5,.3,0,.5],[6,1.4,.95,2]),bounds=([.01,.01,-2,.01],[30,4,.99999,10]),gtol=1e-12,ftol=1e-13)
        sol[tuple(r.x.round(5))]=np.linalg.norm(r.fun)
    for p,e in sol.items(): print(' '.join('%g'%a for a in p),'res=%.6g'%e)
