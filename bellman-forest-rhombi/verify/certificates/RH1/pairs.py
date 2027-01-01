"""Certified V lower bound. Float optimization only proposes rational
weights, which are checked with python-flint Arb balls."""
from pathlib import Path
import sys
from functools import lru_cache
from itertools import product
regenerate="--generate" in sys.argv
if regenerate:
    import numpy as np
    from scipy.optimize import minimize
from verify import arb,D

unit=10**9
N=2**14
def coords(a,t,q):
    alpha=(start*N+(end-start)*a)*D/(4*N)
    b=90*D-alpha/2
    v=center*D/2-t*alpha/N
    w=center*D/2-q*alpha/N
    return [-b,-w-alpha,-w,v,v+alpha,b],(30*D-alpha/2).cos()

@lru_cache(None)
def corner(pt):
    angles,c=coords(*pt)
    if regenerate:
        z=np.exp(1j*np.array(list(map(float,angles))))
        W=np.tri(6)
        Z=np.r_[W,1-W[:-1]]*z
        G=(Z[:,:,None]*Z[:,None,:].conj()).real
        res=minimize(lambda r:-r.sum(),[.7,.15,.15,.15,.15,.7],jac=lambda r:-np.ones(6),
            bounds=[(0,None)]*6,method='SLSQP',constraints={'type':'ineq',
            'fun':lambda r:1-(G@r)@r,'jac':lambda r:-2*(G@r)},tol=1e-11)
        w=[max(0,round(y)) for y in 2*unit*res.x/res.x.sum()]
        w[max(range(6),key=w.__getitem__)]+=2*unit-sum(w)
        print(*pt,*w,file=records)
    else:
        w=weights[pt]
    assert min(w)>=0 and sum(w)==2*unit
    x=[a.cos()*k/unit for a,k in zip(angles,w)]
    y=[a.sin()*k/unit for a,k in zip(angles,w)]
    margin=arb(1)
    for j in range(1,7):
        for sl in [slice(0,j),slice(-j,None)]:
            margin=margin.min(c-(sum(x[sl]).abs_upper()**2+sum(y[sl]).abs_upper()**2).sqrt())
    assert margin.is_finite()
    return w,margin

def equal(angles):
    b=angles[5]
    l=b-60*D
    v,u=angles[3:5]
    w,z=-angles[2],-angles[1]
    A=(b-v).sin()+(b-u).sin()
    B=(b+w).sin()
    C=(b+v).sin()
    E=(b-w).sin()+(b-z).sin()
    # r=sin(l)*(E/B-1)/(A*(E/B)-C), increasing in E/B
    def ok(A,C,B,E,v,u):
        if not (A>C and E>B):return False
        f=E.upper()/B.lower()
        r=l.sin().upper()*(f-1)/(A.lower()*f-C.upper())
        return r<2*(30*D-v).sin() and r<2*(u-30*D).sin() and r<arb('.25')
    return ok(A,C,B,E,v,u) and ok(E,B,C,A,w,z)

def certify(bounds):
    pts=list(product(*bounds))
    ang=[coords(*p)[0] for p in pts]
    hull=[min(row[j].lower() for row in ang).union(max(row[j].upper() for row in ang)) for j in range(6)]
    if equal(hull):return (1,0)
    data=list(map(corner,pts))
    margin=data[0][1]
    for _,m in data[1:]:margin=margin.min(m)
    errors=[]
    for axis in range(3):
        diff=1<<(2-axis)
        err=arb(0)
        for j in range(6):
            angle=max(abs(row[j]-ang[k^diff][j]).upper() for k,row in enumerate(ang))
            maxw=max(row[0][j] for row in data)
            jump=max(abs(row[0][j]-data[k^diff][0][j]) for k,row in enumerate(data))
            err+=angle*(2*jump+maxw*angle)/(8*unit)
        errors.append(err)
    if sum(errors)<margin:return (0,1)
    axis=max(range(3),key=lambda i:float(errors[i]))
    lo,hi=bounds[axis]
    assert hi-lo>=2,(bounds,errors,margin)
    mid=(lo+hi)//2
    left,right=[certify(bounds[:axis]+[s]+bounds[axis+1:]) for s in [(lo,mid),(mid,hi)]]
    return left[0]+right[0],left[1]+right[1]
if __name__=='__main__':
    for start,end,center in [(39,40,56),(40,60,57),(60,120,60)]:
        corner.cache_clear()
        file=Path(__file__).with_name(f"weights-{start/4:g}.txt")
        if regenerate:
            records=file.open("w")
        else:
            weights={}
            for line in file.read_text().splitlines():
                i,j,k,*values=map(int,line.split())
                assert len(values)==6
                weights[i,j,k]=values
        print(start/4,end/4,certify([(0,N)]*3),corner.cache_info())
        if regenerate:records.close()
