import numpy as np
from scipy.optimize import differential_evolution
def width(x,alpha=45,verbose=False):
    n=len(x)//2
    sides=np.r_[x[:n],1-sum(x[:n])]
    p=np.r_[0,np.cumsum(sides*np.exp(1j*np.radians(np.r_[0,x[n:]])))]
    q=(p[:,None]-p)[np.triu_indices(n+2,1)]
    q=np.r_[q,q*np.exp(1j*np.radians(alpha))]
    # distance closest edge via pairwise perpendiculars
    q=np.r_[q,-q]
    z=q[:,None]-q
    z=z[np.triu_indices(len(q),1)]
    u=np.exp(1j*np.angle(z))
    d=(u.conj()[:,None]*q).imag.max(1)
    if verbose:
        w=d.min()
        print('length',np.sin(np.radians(alpha))/w,'norm',1/w,'sides',sides/w,'angles',np.r_[0,x[n:]],'points',p/w)
        print('active',np.unique(np.round((np.degrees(np.angle(u[d<w+1.e-5]))+90)%180,4)))
    return -d.min()
if __name__=='__main__':
    for n in range(1,4):
        res=differential_evolution(lambda x:width(x) if sum(x[:n])<=1 else 5,[(0,1)]*n+[(-180,180)]*n,seed=42,tol=1e-9)
        width(res.x,verbose=True)
