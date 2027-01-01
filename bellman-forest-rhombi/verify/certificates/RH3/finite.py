"""Finite projection tests, adapting round2/boxes.py. --generate writes the certificates."""
from pathlib import Path
from functools import lru_cache
from itertools import product,combinations_with_replacement
from flint import arb,ctx
import sys
if not __debug__:raise RuntimeError
ctx.prec=115
D=arb.pi()/180
N=2**18
unit=10**12
gen='--generate' in sys.argv
def pred(z):
    return arb('28.7191053')+z*(arb('-1.02378252')+z*(arb('.03216515')-z*arb('.00176386')))
def target(z):
    return arb('.90037260')+z*(arb('.002714533')+z*(arb('.0000542415')-z*arb('.000003569')))
def angles(a,t,k):
    p=arb('25.5') if upper else arb('23.7')
    if k=='F':
        v=p
        r=[p,p+a]
    if k=='T':
        v=p+a*t
        r=[v-a,v,v+a]
    if k=='A':
        v=p+(arb('18.5')+a-p)*t
        r=[arb(19),arb(21),arb(23),v,v+a]
    if k=='B':
        v=p+a*t
        r=[v-a,v,p+a,v+a]
    if k in 'EC':
        z=arb('18.5')+3*t if k=='E' else arb('21.5')+4*t
        v=z+a
        r=([z+i*arb('.5') for i in range(7)] if k=='E' else [z])+[v,v+a]
    return [x*D for x in r+[90-a/2]],v
def coords(i,j,k):
    a=lo+(hi-lo)*i/N
    r,v=angles(a,arb(j)/N,key[0])
    s,w=angles(a,arb(k)/N,key[1])
    z=a-8
    return [-x for x in reversed(s)]+r,target(z),v,w,a
if gen:
    import numpy as np
    from scipy.optimize import minimize
def propose(ang):
    n=len(ang)
    z=np.exp(1j*np.array([float(x) for x in ang]))
    W=np.tri(n)
    Z=np.r_[W,1-W[:-1]]*z
    G=(Z[:,:,None]*Z[:,None,:].conj()).real
    guess=np.full(n,.6/(n-2));guess[0]=guess[-1]=.8
    def opt(x):
        res=minimize(lambda r:-r.sum(),x,jac=lambda r:-np.ones(n),bounds=[(0,None)]*n,
            method='SLSQP',constraints={'type':'ineq','fun':lambda r:1-(G@r)@r,'jac':lambda r:-2*(G@r)},tol=1e-11,options={"maxiter":50})
        return res.x
    x=opt(guess)
    if max((G@x)@x)>1.00000001:x=opt(np.full(n,1/n))
    f=[max(0,round(y)) for y in 2*unit*x/x.sum()]
    f[max(range(n),key=f.__getitem__)]+=2*unit-sum(f)
    return f
@lru_cache(None)
def corner(pt):
    ang,c,*_=coords(*pt)
    if gen:
        f=propose(ang)
        print(*pt,*f,file=out)
    else:f=weights[pt]
    assert len(f)==len(ang) and min(f)>=0 and sum(f)==2*unit
    x=[a.cos()*k/unit for a,k in zip(ang,f)]
    y=[a.sin()*k/unit for a,k in zip(ang,f)]
    m=arb(0)
    for s in (1,-1):
        u=v=arb(0)
        for i,j in zip(x[::s],y[::s]):
            u+=i;v+=j
            m=m.max(u*u+v*v)
    assert m.is_finite()
    return f,c-m.sqrt()
def hull(z):
    return min(t.lower() for t in z).union(max(t.upper() for t in z))
def certify(bounds):
    pts=list(product(*bounds))
    cols=list(zip(*(coords(*p) for p in pts)))
    ang=cols[0]
    v,w,a=map(hull,cols[2:])
    if key in ('EE','TT'):
        p=pred(a-8)
        if abs(v-p)<rad and abs(w-p)<rad:
            counts[0]+=1
            return
    data=list(map(corner,pts))
    m=min(t.lower() for f,t in data)
    if not m>0 and (key not in ('EE','TT') or max(j-i for i,j in bounds)<256):
        p=pts[min(range(8),key=lambda i:float(data[i][1]))]
        print('FAILED',key,p,coords(*p)[2:],data[pts.index(p)],flush=True)
        raise ValueError
    errors=[]
    for ax in range(3):
        step=4>>ax
        e=arb(0)
        for j in range(len(ang[0])):
            d=max(abs(row[j]-ang[k^step][j]).upper() for k,row in enumerate(ang) if not k&step)
            if d==0:continue
            f=max(row[0][j] for row in data)
            jump=max(abs(row[0][j]-data[k^step][0][j]) for k,row in enumerate(data) if not k&step)
            e+=d*(2*jump+f*d)/(8*unit)
        if ax==0:e+=arb('.000070')*((hi-lo)*(bounds[0][1]-bounds[0][0])/N)**2/4
        errors.append(e)
    if sum(errors)<m:
        counts[1]+=1
        return
    ax=max(range(3),key=lambda k:float(errors[k]))
    i,j=bounds[ax]
    assert j-i>=2,(bounds,errors,m)
    mid=(i+j)//2
    for r in [(i,mid),(mid,j)]:certify(bounds[:ax]+[r]+bounds[ax+1:])
if __name__=='__main__':
  for idx,(l,h,radius) in enumerate([('7.96','8.05','.48'),('7.25','7.96','.41'),('6.85','7.25','.22'),('6.68','6.85','.1')]):
    upper=idx==0
    lo,hi,rad=map(arb,(l,h,radius))
    for pair in combinations_with_replacement('ABCEF' if upper else 'FT',2):
        key=''.join(pair)
        name=key+str(idx)
        if len(sys.argv)>1+int(gen) and name not in sys.argv and str(idx) not in sys.argv:continue
        file=Path('weights')/(name+'.txt')
        if gen:out=file.open('w')
        else:
            weights={}
            for row in file.read_text().splitlines():
                i,j,k,*f=map(int,row.split())
                weights[i,j,k]=f
        counts=[0]*2
        corner.cache_clear()
        certify([(0,N)]*3)
        if gen:out.close()
        print(name,*counts,corner.cache_info().currsize,flush=True)
