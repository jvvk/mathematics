import numpy as np
from scipy.optimize import linprog
def project(t):
    return np.maximum(0,np.cos(np.radians(t)))
def solve(angles,step=.5):
    t=np.arange(-180,180,step)
    m=project(t[None,:]-np.array(angles)[:,None])
    eq=np.sin(np.radians(t))[None,:]
    res=linprog(np.ones(len(t)),-m,-np.ones(len(m)),eq,[0])
    return res.fun,list(zip(t[res.x>1e-7],np.round(res.x[res.x>1e-7],4)))
if __name__=='__main__':
    for s in [[90,0],[90,45,-45],[90,0,45,-45],[90,30,-30],[90,30,-60],[90,-15,75],[90,-15,75,-75,15],[90,0,22.5,-67.5],[45,-45,0,75,-15],[45,-45,0,75,-15,-75,15], [45,-45,0,67.5,-67.5]]:
        print(s,solve(s))
