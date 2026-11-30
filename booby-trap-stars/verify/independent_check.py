"""Independent check (written by Codex, OpenAI; shares no code with certificate.py). Standard library only.
Usage: python3 independent_check.py lemma|grid|edge"""
from fractions import Fraction as F
from itertools import product
from math import prod
import random
import sys

Z=F(0); O=F(1)
def partitions(s,n,cap):
    if not n:
        if not s: yield ()
        return
    for v in range(min(cap,s-n+1),0,-1):
        for tail in partitions(s-v,n-1,v): yield (v,)+tail

def Wstar(a):
    n=len(a); best=Z
    for mask in range(1,1<<n):
        s=sum((a[j] for j in range(n) if mask>>j&1),Z)
        r=n-mask.bit_count()
        d=1/s+sum((1/a[j] for j in range(n) if not(mask>>j&1)),Z)
        best=max(best,r/d)
    return best

def mass(a,w,y):
    # Direct antiderivative of the proposed unconditional density.
    if a<=w: return Z
    z=min(y,a-w)
    return w*(1/(a-z)-1/a)

def min_phi(a):
    # Enumerate all possible active-cap counts and solve stationarity exactly.
    a=sorted(a); r=len(a)
    for h in range(r+1):
        c=(1-sum(a[:h],Z))/(r-h+1)
        if c>0 and all(v<=c for v in a[:h]) and all(v>=c for v in a[h:]):
            b=a[:h]+[c]*(r-h)
            return sum((1/v for v in b),Z)+1/c
    raise AssertionError(('no stationary candidate',a))

def check_star(a):
    w=Wstar(a); m=[mass(v,w,v) for v in a]
    assert max(a)<=2*w
    assert sum(m,Z)<=1
    assert all(v==max(Z,1-w/a[j]) for j,v in enumerate(m))
    count=0
    for mask in range(1,1<<len(a)):
        e=[a[j] for j in range(len(a)) if mask>>j&1]
        assert len(e)/min_phi(e)<=w, (a,e,w)
        count+=1
    return w,1-sum(m,Z),count

def main(mode):
    if mode not in ('lemma', 'grid', 'edge'):
        sys.exit('usage: independent_check.py lemma|grid|edge')
    if mode=='lemma':
        stars=cases=0; least=O
        for M in range(3,25):
            for n in range(3,min(7,M)+1):
                for p in partitions(M,n,(M-1)//2):
                    a=tuple(F(v,M) for v in p)
                    w,center,k=check_star(a); stars+=1; cases+=k; least=min(least,center)
        print(f'exhaustive: denominators 3..24, n=3..7, positive sorted lengths, max(a)<1/2')
        print(f'stars={stars}; nonempty E optimizations={cases}; violations=0; min_center_mass={least}')
    elif mode=='grid':
        stars=intervals=centers=0; max_excess=Z; false_mass=0
        for M in range(3,13):
            for n in range(3,min(5,M)+1):
                for p in partitions(M,n,(M-1)//2):
                    a=tuple(F(v,M) for v in p); w=Wstar(a); stars+=1
                    cm=1-sum((mass(v,w,v) for v in a),Z)
                    coords=[tuple(F(i,2*M) for i in range(2*v+1)) for v in p]
                    tables=[tuple(mass(v,w,y) for y in c) for v,c in zip(a,coords)]
                    for aj,ys,ms in zip(a,coords,tables):
                        for i,x in enumerate(ys):
                            for k in range(i,len(ys)):
                                z=ys[k]; q=(z-x)*(1-(ms[k]-ms[i])); intervals+=1
                                assert q<=w,(a,x,z,q,w)
                                max_excess=max(max_excess,q-w)
                                if ms[k]-ms[i]<mass(aj,w,z-x): false_mass+=1
                    for indices in product(*(range(len(c)) for c in coords)):
                        length=sum((coords[j][i] for j,i in enumerate(indices)),Z)
                        mu=cm+sum((tables[j][i] for j,i in enumerate(indices)),Z)
                        q=length*(1-mu); centers+=1
                        assert q<=w,(a,indices,q,w)
                        max_excess=max(max_excess,q-w)
        print('direct density integration: denominators 3..12, n=3..5, endpoint/depth mesh 1/(2M)')
        print(f'stars={stars}; arc_intervals={intervals}; center_sets={centers}; payoff_violations=0; max(payoff-W)={max_excess}')
        print(f'counterexamples to near-interval mass comparison={false_mass}')
    elif mode=='edge':
        rng=random.Random(20261129); count=cases=0
        for _ in range(150):
            n=rng.randrange(3,11)
            while True:
                p=sorted([rng.randrange(1,10001) for j in range(n)],reverse=True)
                if 2*p[0]<sum(p): break
            _,_,k=check_star(tuple(F(v,sum(p)) for v in p)); count+=1; cases+=k
        print(f'seed=20261129; random rational stars={count}; nonempty E optimizations={cases}; violations=0')
        for a in [(F(1,3),)*3,(F(1,4),)*4,(F(1,5),)*5,
                  (F(2,5),F(2,5),F(1,5)),(F(499999999,10**9),F(499999999,10**9),F(2,10**9)),
                  (F(1,2),F(1,4),F(1,4))]:
            w,c,k=check_star(a)
            print('a='+str(tuple(map(str,a)))+' W='+str(w)+' center='+str(c)+' violations=0')
        a=(F(3,5),F(1,5),F(1,5))
        print('outside hypothesis: a=(3/5,1/5,1/5); uncut W='+str(Wstar(a))+'; half-length two-piece partition guarantee=1/4')
        a=F(1,3); w=F(2,9); L=F(1,18)
        print('Step 1 counterexample: a=1/3 W=2/9 L=1/18; near_mass='+str(mass(a,w,L))+'; leaf_mass='+str(mass(a,w,a)-mass(a,w,a-L)))
        for n in (3,5):
            a=[F(1,n)]*n; w=Wstar(a)
            print(f'odd symmetric n={n}: proposed support={F(1,n)-w}; source Theorem 14 support={F(4,n*(n*n-1))}')


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else '')
