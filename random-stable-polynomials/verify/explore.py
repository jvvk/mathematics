import numpy as np
from scipy.special import gammaln,betaln
rng=np.random.default_rng(2345)
M=100000
a=np.ones((M,1))
logw=np.zeros(M)
last=1
print('n q ratio se ESS E(1/norm²) nE(c²) E(t²)n')
for n in range(1,61):
    # importance proposal: narrower reflection coefficients
    p=n//2+1
    q=(n-1)//2+1
    s=n*.5
    t=rng.beta(p+s,q+s,M)*2-1
    logw+=betaln(p+s,q+s)-(2*s)*np.log(.5)-s*np.log1p(-t*t)+ (p+q-1)*np.log(2)
    a=np.column_stack((a,np.zeros(M)))
    a+=t[:,None]*a[:,::-1]
    norm=(a*a).sum(axis=1)
    c=(a[:,1:]*a[:,:0:-1]).sum(axis=1)/norm
    w=np.exp(gammaln((n+1)/2)-(n+1)/2*np.log(np.pi)+logw-(n+1)/2*np.log(norm))
    z=w.mean()
    if n<21 or n%5==0:
        print(n,' '.join('%.7g'%x for x in (z,z/last,w.std()/M**.5,w.sum()**2/(w@w),np.average(1/norm,weights=w),n*np.average(c*c,weights=w),n*np.average(t*t,weights=w))),flush=True)
    last=z
