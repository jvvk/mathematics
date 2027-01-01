"""Proof for 18 to 30 degrees. Floating optimization proposes integer
weights. Only the checks with integers and Arb balls are authoritative."""
from functools import lru_cache
from itertools import product
import numpy as np
from scipy.optimize import minimize
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verify import arb,D,box

def gaps():
    for i in range(1800,3000):
        a=box(i,i+1,100)
        b=90*D-a/2
        l=30*D-a/2
        # bound D/B of the opposite pair
        w=box(3440-i-1,2300,100)
        # upper bound the ratio using the largest numerator
        ratio=((b-(344*D/10-a)).sin()+(b-344*D/10).sin())/(b+w).sin().lower()
        for u,limit in [(36*D,2*(44*D/10).sin()),(23*D+a,2*(6*D).sin())]:
            A=(b-23*D).sin()+(b-u).sin()
            assert A>1 and ratio>1
            r=l.sin()*(ratio-1)/(A*ratio-1)
            assert r<limit,(i,r,limit)
    assert 4+4*(18*D).cos()**2<(3*(21*D).cos())**2
    assert 7<(3*(21*D).cos())**2
    print('Paired gaps: 1200 boxes passed. Vertical case passed.')

unit=10**9
N=2**10
def coords(a,t,q):
    # affine separately in the three integer grid coordinates
    alpha=18*D+12*D*a/N
    b=90*D-alpha/2
    v=23*D+114*D*t/(10*N)
    s=306*D/10+(2*q-N)*alpha/(2*N)
    return [-b,-s,v,b],(30*D-alpha/2).cos()

@lru_cache(None)
def corner(pt):
    angles,c=coords(*pt)
    z=np.exp(1j*np.array(list(map(float,angles))))
    W=np.tri(4)
    Z=np.r_[W,1-W[:-1]]*z
    G=(Z[:,:,None]*Z[:,None,:].conj()).real
    res=minimize(lambda r:-r.sum(),[.7,.3,.3,.7],jac=lambda r:-np.ones(4),
        bounds=[(0,None)]*4,method='SLSQP',constraints={'type':'ineq',
        'fun':lambda r:1-(G@r)@r,'jac':lambda r:-2*(G@r)},tol=1e-11)
    w=[max(0,round(y)) for y in 2*unit*res.x/res.x.sum()]
    w[max(range(4),key=w.__getitem__)]+=2*unit-sum(w)
    assert min(w)>=0 and sum(w)==2*unit
    # Exact test of proposed rational weights
    x=[a.cos()*k/unit for a,k in zip(angles,w)]
    y=[a.sin()*k/unit for a,k in zip(angles,w)]
    margin=arb(1)
    for j in range(1,5):
        for sl in [slice(0,j),slice(-j,None)]:
            margin=margin.min(c-(sum(x[sl])**2+sum(y[sl])**2).sqrt())
    assert margin>0,(pt,margin)
    return w,margin

def certify(bounds):
    pts=list(product(*bounds))
    data=list(map(corner,pts))
    margin=data[0][1]
    for _,m in data[1:]:margin=margin.min(m)
    # Bound interpolation error one variable at a time
    da,dt,dq=[(hi-lo)/N for lo,hi in bounds]
    span=[[6*da,6*da,0,6*da],[0,0,11.4*dt,0],[0,(18+12*bounds[0][1]/N)*dq,0,0]]
    errors=[]
    for axis in range(3):
        diff=1<<(2-axis)
        err=arb(0)
        for j in range(4):
            if not span[axis][j]:continue
            angle=(arb(span[axis][j])+arb('1e-12'))*D
            maxw=max(row[0][j] for row in data)
            jump=max(abs(row[0][j]-data[k^diff][0][j]) for k,row in enumerate(data))
            err+=angle*(2*jump+maxw*angle)/(8*unit)
        errors.append(err)
    if sum(errors)<margin:return 1
    axis=max(range(3),key=lambda i:float(errors[i]))
    lo,hi=bounds[axis]
    assert hi-lo>=2
    mid=(lo+hi)//2
    return sum(certify(bounds[:axis]+[s]+bounds[axis+1:]) for s in [(lo,mid),(mid,hi)])
if __name__=='__main__':
    gaps()
    print('Central case:',certify([(0,N)]*3),'boxes passed.',corner.cache_info())
