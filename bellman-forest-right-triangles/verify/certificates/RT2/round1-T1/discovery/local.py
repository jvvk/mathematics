from grid import *
from itertools import combinations
from scipy.optimize import minimize
def calc(d):
    # first pair -90 and 120, other 90 and -60 rotated by d
    A=np.array([[-1,0,0,0],[0,R*pol(120),0,0],[0,0,1j*R*pol(d),0],[0,0,0,pol(-150+d)],[0,-2j,0,0],[0,0,2*pol(-120+d),0]])
    B=-A[:,[2,3,0,1]] # correct rotation
    B=B*pol(np.array([d,d,-d,-d,d,-d]))[:,None]
    return A,B
def opt(d,detail=False,full=False):
    m=[]
    for A in calc(d):
        c=range(1,64) if full else [15,63]
        for i in c:m.append(sum(A[j] for j in range(6) if i>>j&1))
    m=np.array(m)
    f=lambda x:(abs(m@np.r_[x[:3],4-sum(x[:3])])**2)
    r=minimize(lambda x:x[3],np.ones(4),constraints={'type':'ineq','fun':lambda x:x[3]-f(x)},tol=1e-12)
    w=np.r_[r.x[:3],4-sum(r.x[:3])]
    print(d, np.round(w,5),4*R/np.sqrt(r.fun),np.round(abs(m@w).max(),6))
    if detail:
        for i in np.where(abs(m@w)>3.86)[0]:
            print(i//63,bin(i%63+1),m[i]@w,abs(m[i]@w))
if __name__=='__main__':
 for d in range(-40,41,5):opt(d)
 for d in range(-40,41,5):opt(d,d==0,True)
