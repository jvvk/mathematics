from order import *
def matrices(n,x,y,s=0,force=True):
 # normals CCW start b=0, a=n/2; test theta (-y).
 # x,y angles measured from b, grid steps. s uncertainty on upper side
 h=n//2
 c=np.c_[coeff(n),np.zeros(n)]
 c[h,-1]=1
 # split a: extra +1 to first, entire normal in second
 M=[]
 for i,t in enumerate([x,y]):
    C=c.copy()
    if i==0:C[h,:n]=0
    else:C[h,-1]=-1;C=C[(-np.arange(n))%n]
    # omit b
    P=C.cumsum(0)
    # if x integer, normal x reached before a AND held until a (tie split?) at x, resides at left
    # t is leftmost normal reached just before a (incl tie). all intervals before a have i>=t, after a i<=t.
    for j in range(1,h):
        for k in range(max(1,t),j+1):M.append(P[j]-P[k-1])
    for k in range(1,min(h,t+s+1)+1):M.append(P[h]-P[k-1])
 return np.array(M)
def solve(m,q=24,detail=False):
 n=m.shape[1]-1
 a=(pol(np.arange(q)*360/q)[:,None,None]*m).real.reshape((-1,n+1))
 c=np.r_[-np.ones(n),0]
 r=linprog(c,a,np.ones(len(a)),bounds=[(0,None)]*n+[(None,None)])
 if not r.success:return 0
 if detail:
    print([(i,round(v,5)) for i,v in enumerate(r.x) if abs(v)>1e-7])
    print([(i,round(v,5),np.round(m[i]@r.x,4)) for i,v in enumerate(-r.ineqlin.marginals.reshape((q,-1)).sum(0)) if v>1e-7])
 return -r.fun*R/max(abs(m@r.x))
if __name__=='__main__':
 for n in [12,24,48]:
    for x in range(0,n//2+1,n//12):
        print(x,[round(float(solve(matrices(n,x,y))),4) for y in range(0,x+1,n//12)])
