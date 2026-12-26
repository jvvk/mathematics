"""Extra exact check of interval recursion, for h=0,1,2, using complex rectangles."""
from fourier import weights,D
from combine import mom
from itertools import product
from functools import cache

def check(n,h,f):
    W=weights(n,h,False,f)|weights(n,h,True,0)
    @cache
    def rec(j,idx):
        if j==0:return D,D,0,0
        R=[0,0,0,0]
        for bits in product((0,1),repeat=2*h):
            t=tuple(sorted(j-x if y else x for x,y in zip(idx,bits)))
            if j in t:continue
            r,s,u,v=rec(j-1,t)
            k=sum(bits)
            x,y=W[j,k]
            if j%2 and k%2:r,s,u,v=-v,-u,r,s
            for i,(p,q) in enumerate(((r,s),(u,v))):
                z=x*p,x*q,y*p,y*q
                R[2*i]+=min(z)
                R[2*i+1]+=max(z)
        return tuple(-((-z)//D) if i%2 else z//D for i,z in enumerate(R))
    A=B=0
    for t in product(range(n),repeat=h):
        a,b,u,v=rec(n-1,tuple(sorted(t+t)))
        assert u==v==0
        A+=a;B+=b
    assert (A,B)==mom[n,f,h]
    rec.cache_clear()
for n in range(18,22):
    for f in range(5):
        for h in range(3):check(n,h,f)
    print(n,"passed",flush=True)
