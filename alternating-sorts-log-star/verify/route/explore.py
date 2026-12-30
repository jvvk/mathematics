import numpy as np
from itertools import product
from collections import Counter
from fractions import Fraction
def sort(M):
    for t in range(1,10000):
        if t>1: M=M.T
        idx=np.argsort(np.ascontiguousarray(np.packbits(M,axis=1)).view('V'+str((M.shape[1]+7)//8)).ravel(),kind='stable')
        delta=np.where(idx!=np.arange(len(M)))[0]
        if t>1 and not len(delta): return
        M=M[idx]
        yield (int(delta[0]) if len(delta) else len(M), int(np.count_nonzero(idx==np.arange(len(M)))),int(np.where(M.any(axis=0))[0][0]) if M.any() else len(M))
if __name__=='__main__':
    for n in range(1,5):
        c=Counter(len(list(sort(np.array(b).reshape(n,n)))) for b in product(range(2),repeat=n*n))
        print(n,c,Fraction(sum(c.elements()),c.total()))
    rng=np.random.default_rng(47)
    for n in (20,100,1000,5000):
        for _ in range(4):
            print(n,*sort(rng.integers(0,2,(n,n),dtype='uint8')))
