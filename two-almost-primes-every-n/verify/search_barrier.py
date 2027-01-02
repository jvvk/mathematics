# Optional witness search. The integer verification uses only the rows it writes.
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
def patterns(k,n):
    assert n%2
    rows=[]
    for i in range(2*k,n//2):
        rows.append((i,))
    for i in range(k,n):
        for j in range(i,n):
            l=(n-3)//2-i-j
            if l<j:break
            rows.append((i,j,l))
    x=[];y=[];z=[]
    for a,row in enumerate(rows):
        if len(row)==1:
            x.extend([row[0],n-1-row[0]])
            y.extend([a,a])
            z.extend([4,4])
        else:
            for i in row:
                x.extend([2*i,2*i+1])
                y.extend([a,a])
                z.extend([1,1])
    res=linprog(-np.ones(len(rows)),A_ub=csc_matrix((z,(x,y)),shape=(n,len(rows))),b_ub=4/np.arange(1,n+1))
    return [(*r,int(10**8*u)) for r,u in zip(rows,res.x) if u>1e-8]
if __name__=='__main__':
    # Take a new grid only when the old mass cannot cover the threshold.
    D=[int(x.split()[1]) for x in open('deficit.out')]
    mass=0
    for i in range(4200,6501):
        target=10**12-D[i] if i<6500 else 10**12
        if mass*10**4>=target: continue
        for k in [5,9,13,17,21,27,35,43,53,63]:
            n=2*((2*k*i-1000)//2000)+1
            rows=patterns(k,n)
            m=sum(row[-1] for row in rows)
            if m*10**4>=target and (m*10**4>=target+10000000000 or m>=10**8 or k>=17):
                print(k,n,len(rows))
                for row in rows:print(*row)
                mass=m
                break
        else:raise ValueError(i,target,m)
