"""Finite projection tests. Invoke --generate once to search for certificates."""
from pathlib import Path
from functools import lru_cache
from itertools import product,combinations_with_replacement
from flint import arb,ctx
import sys
if not __debug__:raise RuntimeError
ctx.prec=120
D=arb.pi()/180
N=2**17
unit=10**10
more=False
last=False
gen='--generate' in sys.argv
if gen:
    import numpy as np
    from scipy.optimize import minimize
def angles(a,t,k):
    q=arb('35.35')
    Q=q-a
    b=90-a/2
    if k=='A':
        v=Q+(arb('19.65')+a-Q)*t
        r=[arb('19.65'),arb('20.45'),v,v+a]
    if k=='B':
        v=Q+a*t
        r=[v-a,v,q,v+a]
    if k=='C':
        v=21+(Q-21)*t
        r=[v,v+a]
    if k=='D':
        v=arb('19.36')+arb('1.64')*t
        r=[v,arb(21),Q,v+a]
    return [x*D for x in r+[b]],v
def coords(i,j,k):
    a=lo+(hi-lo)*i/N
    r,v=angles(a,arb(j)/N,key[0])
    s,w=angles(a,arb(k)/N,key[1])
    z=a-9
    target=(30*D-a*D/2).cos() if upper else arb('.90316755')+arb('.0028056')*z+arb('.00000415')*z*z
    if more:target+=arb(".000010")*(arb("8.7")-a).max(0)**3
    if last:target=arb('.90057942')+arb('.0027810')*(a-arb('8.075'))
    return [-x for x in reversed(s)]+r,target,v,w,a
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
def equal(a,v,w):
    b=90*D-a/2
    l=b-60*D
    def ok(v,w):
        A=(b-v).sin()+(b-v-a).sin()
        B=(b+w).sin()
        C=(b+v).sin()
        E=(b-w).sin()+(b-w-a).sin()
        if not (A>C and E>B):return False
        f=E.upper()/B.lower()
        r=l.sin().upper()*(f-1)/(A.lower()*f-C.upper())
        return r<2*(30*D-v).sin() and r<2*(v+a-30*D).sin() and r<arb('.25')
    return ok(v,w) and ok(w,v)
def certify(bounds):
    pts=list(product(*bounds))
    cols=list(zip(*(coords(*p) for p in pts)))
    ang=cols[0]
    v,w,a=map(hull,cols[2:])
    if more and (key in ('AA','AE','EE') or (not last and key=='CE' and a<arb('8.6') and v-a<arb('20.6'))) and min(v.lower(),w.lower())>arb('27.1'):
        counts[0]+=1
        return
    if not more and key=='AA' and a<arb('9.651') and min(v.lower(),w.lower())>arb('27.12') and max(v.upper(),w.upper())<arb('28.55'):
        counts[0]+=1
        return
    if not more and key in ('BB','BC','CC') and equal(a*D,(v-a if key[0]=='B' else v)*D,(w-a if key[1]=='B' else w)*D):
        counts[1]+=1
        return
    data=list(map(corner,pts))
    m=min(t.lower() for f,t in data)
    if not m>0 and (key not in ('AA','AE','EE','CE') or max(j-i for i,j in bounds)<128):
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
        if ax==0 and not upper:e+=(arb('.000023') if more else arb('.00000415'))*((hi-lo)*(bounds[0][1]-bounds[0][0])/N)**2/4
        errors.append(e)
    if sum(errors)<m:
        counts[2]+=1
        return
    ax=max(range(3),key=lambda k:float(errors[k]))
    i,j=bounds[ax]
    assert j-i>=2,(bounds,errors,m)
    mid=(i+j)//2
    for r in [(i,mid),(mid,j)]:certify(bounds[:ax]+[r]+bounds[ax+1:])
if __name__=='__main__':
    for upper in (True,False):
        lo,hi=map(arb,('9.6282','9.75') if upper else ('9.1','9.6282'))
        for pair in combinations_with_replacement('ABCD',2):
            key=''.join(pair)
            name=key+str(int(upper))
            if len(sys.argv)>1+int(gen) and name not in sys.argv:continue
            file=Path('certs')/(name+'.txt')
            if gen:out=file.open('w')
            else:
                weights={}
                for row in file.read_text().splitlines():
                    i,j,k,*f=map(int,row.split())
                    weights[i,j,k]=f
            counts=[0]*3
            corner.cache_clear()
            certify([(0,N)]*3)
            if gen:out.close()
            print(name,*counts,corner.cache_info().currsize,flush=True)
