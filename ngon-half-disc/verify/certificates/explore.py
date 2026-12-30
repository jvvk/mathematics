"""Exploratory only. Integrate out the largest gap by bisection."""
import numpy as np
rng = np.random.default_rng(2388421)
print(' n   p_n estimate    q_n/(n/2^(n-1))   (n-1)*(ratio-1)   SE(last)')
for n in (3,4,5,6,7,8,9,10,12,16,20,30,50,100,200,500):
    m = n - 1
    vals = []
    for _ in range(10 if n <= 20 else 3):
        x = rng.exponential(size=(10000,m))
        x /= x.sum(axis=1,keepdims=True)
        hi = 2/(1+x.max(axis=1))
        lo = np.ones_like(hi)
        for j in range(38):
            r = (hi+lo)*0.5
            good = (np.sin(np.pi*r[:,None]*x).sum(axis=1)-np.sin(np.pi*r) > np.pi)
            hi = np.where(good,r,hi)
            lo = np.where(good,lo,r)
        vals.extend(lo**m)
    ratio = np.mean(vals)
    print('%3d %14.9f %15.7f %18.5f %10.5f' % (n,1-n*2.**-m*ratio,ratio,m*(ratio-1),m*np.std(vals)/np.sqrt(len(vals))),flush=True)
