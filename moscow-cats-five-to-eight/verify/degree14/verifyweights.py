"""Verify the real inequalities. No LP solver or approximate search is needed."""
from flint import arb, acb, fmpz_poly, ctx
from math import gcd
from collections import Counter
import json, sys
ctx.prec=100
def minimum(p):
    a=fmpz_poly(p)
    s=fmpz_poly([])
    for n in range(1,601):
        s=(1+s.left_shift(1))%a
        if gcd(*s.coeffs())>=9:return n
    return 601
def check(p,k,kind,data):
    z=[r for r,e in fmpz_poly(p).complex_roots()]
    zz=[1/r for r in z]
    if kind==2:
        j,h=data
        a=(z+zz)[j]
        r=abs(a)
        assert r<1
        t=acb(1,h)
        v=t*(1-a)
        # B <= 1, so using cap 1/k also gives an upper bound.
        U=arb(0)
        for i in range(180):
            U+=v.real.max(0).min(arb(1)/k)
            v*=a
        U+=abs(v)/(1-r)
        if not U+abs(t)*r**17<1:
            B=1-abs(t)*r**minimum(p)
            assert B>0
            v=t*(1-a)
            M=arb(0)
            for i in range(180):
                M+=v.real.max(0).min(B/k)
                v*=a
            assert M+abs(v)/(1-r)<B
    else:
        N=minimum(p)
        masks=set()
        assert len({branch[0] for branch in data})==1
        for side,L,I,T,coef in data:
            assert 1<=L<=8 and 0 in I and len(set(I))==len(I) and all(0<=i<L for i in I)
            code=sum(1<<i for i in I)
            masks.update(range(code,256,1<<L))
            roots=sorted([a for a in [z,zz][side] if a.imag>=0 and abs(a)<arb(999)/1000],key=lambda a:float(abs(a)))
            v=[acb(x,y) for x,y in coef]
            assert len(v)<=len(roots)
            goal=sum((b/(1-a)).real for a,b in zip(roots,v)).max(0)
            goal+=sum(abs(b/(1-a))*abs(a)**N for a,b in zip(roots,v))
            left=arb(0)
            for i in range(T):
                w=sum(b.real for b in v)
                if i in I:left+=w
                elif i>=L:left+=w.min(0)
                v=[b*a for a,b in zip(roots,v)]
            left-=sum(abs(b)/(1-abs(a)) for a,b in zip(roots,v))
            assert left>goal/k
        assert masks==set(range(1,256,2))
def load(file):
    return Counter(tuple(json.loads(line.split(' ',1)[1])) for line in open(file))
if __name__=='__main__':
    from glob import glob
    todo=load('allpass')
    assert sum(todo.values())==31331
    for k in range(10,22):
        counts=Counter()
        for file in (sorted(glob('w10.*')) if k==10 else ['w'+str(k)]):
            for line in open(file):
                p,K,kind,data=json.loads(line)
                assert k==K and todo[tuple(p)]>0
                check(p,k,kind,data)
                todo[tuple(p)]-=1
                counts[kind]+=1
        todo=+todo
        assert todo==load('a'+str(k))
        print(k,counts[2],counts[1]+counts[8],sum(todo.values()),flush=True)
