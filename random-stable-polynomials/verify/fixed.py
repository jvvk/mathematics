"""Independent fixed-degree importance samples using a common beta law per degree."""
import numpy as np
from scipy.special import gammaln, betaln, logsumexp
rng = np.random.default_rng(612345)
def batch(n, size):
    # t=2 beta(p,p)-1 with variance 2/(3n+2)
    p=.75*n
    a=np.zeros((size,n+1))
    a[:,0]=1
    lw=np.full(size,gammaln(.5*(n+1))-.5*(n+1)*np.log(np.pi)
               + n*(betaln(p,p)+(2*p-1)*np.log(2)))
    for j in range(1,n+1):
        t=rng.beta(p,p,size)*2-1
        lw+=((j-1)//2-p+1)*np.log1p(-t*t)
        if j%2==0:
            lw+=np.log1p(t)
        a[:,:j+1]+=t[:,None]*a[:,j::-1]
    return lw-(n+1)/2*np.log((a*a).sum(axis=1))

print('n logprob base relSE ESS')
for n in [8,12,16,20,24,32,40,48,64,80,96,128]:
    lw=np.concatenate([batch(n,5000) for _ in range(30)])
    logq=logsumexp(lw)-np.log(len(lw))
    w=np.exp(lw-logq)
    print(n,*('%.8g'%x for x in (logq,np.exp(logq/n),w.std()/np.sqrt(len(w)),w.sum()**2/(w@w))),flush=True)
