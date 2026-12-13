"""Read the certificate tables, check coverage, dimensions and published lists.
No primality assumption on the large residual integers is made."""
from math import prod, comb
from itertools import combinations
from collections import Counter
from pathlib import Path
import sys
assert __debug__

controls={3:[2],4:[3,5,7],5:[2,3,7,11,131,193,599,3541,8009],
6:[2,5,7,11,13,19,23,29,37,47,61,67,73,97,257,811,983,1069,1087,1187,
   1487,1499,1901,2287,3209,3877,3881,4019,4943,5471,6983,8699,9337,
   15131,15823,20771,21379,23993,150203,266587,547061,685177,885061,
   1030951,7783207,17250187,40362599,9348983563,70016757407,2610767527031,
   225833117528659,7390044713023799,51313000813080529]}

def dims(n):
    for t in range(2,n-2):
        D=list(range(n-1-t,n-1))
        a=(sum(D)-t)//2
        b=sum(D)-t-a
        if t>=3: assert sum(D[:3])>b
        def S(u): return 0 if u<0 else comb(u+t-1,t-1)
        def data(h):
            pairs=[(i,j) for i,j in combinations(D,2) if i+j<=h]
            for j in D: assert sum(v==j for _,v in pairs)<=2
            k=sum(S(h-i-j) for i,j in pairs)
            r=sum(S(h-i) for i in D)-k
            return k,r,S(h)-r
        k,r,H=data(a)
        l,u,h=data(b)
        assert h==H
        degree=t*h+r+u-k-l
        assert degree==sum(prod(D)//d for d in D)
        print(D,'a,b',a,b,'k',k,l,'r',r,u,'H',h,'size',S(a)+u,'degree',degree)

def read(n):
    seq={}
    for line in Path(f'degree{n}.out').read_text().splitlines():
        m,w,v=line.split()
        assert n==int(m) and w not in seq and len(w)==n-2
        assert max(w)>'0' and all(int(x)<=1+int(max('0'+w[:j])) for j,x in enumerate(w))
        seq[w]=int(v,16)
        assert seq[w]>0
    S=[1]
    for _ in range(n-1):
        S=[0]+[k*(S[k] if k<len(S) else 0)+S[k-1] for k in range(1,len(S)+1)]
    hist=Counter(int(max(w)) for w in seq)
    assert [hist[t] for t in range(1,n-1)]==S[2:]
    print('n',n,'rows',len(seq),'counts',sorted(hist.items()))
    return seq

def primes(N):
    a=bytearray([1])*(N+1)
    for i in range(2,N+1):
        if a[i]:
            yield i
            a[2*i::i]=bytes(N//i-1)

def verify(n):
    dims(n)
    seq=read(n)
    if n<=6:
        observed=set()
        for v in seq.values():
            for p in controls[n]:
                while v%p==0:
                    observed.add(p)
                    v//=p
            assert v==1
        assert observed==set(controls[n])
        print('exact support matches all',len(observed),'primes',sorted(observed))
        return
    N=100000
    val=prod(seq.values())
    assert val>0
    known=[p for p in primes(N) if val%p==0]
    first=next(p for p in primes(N) if n%p and p not in known)
    assert first=={7:127,8:419}[n]
    print('first good prime not dividing n',first,'bad primes through',N,len(known))
    print('bad through 1000',[p for p in known if p<=1000])
    print('good through 1000',[p for p in primes(1000) if p not in known])
    if n==7:
        p=int('24984712021698392647916525667237483011737174983678606896870094983849'
              '9096141806825287856933123954724798488422551659890912229726792102063')
        assert val%p==0
        print('CLO largest bad prime divides product')
    if n==8:
        print('bit lengths: product',val.bit_length(),'maximum row',max(seq.values()).bit_length())
        for m in range(2,8):
            data={w:v for w,v in seq.items() if w.startswith('0'*(m-2))}
            print('multiplicity >=',m,'rows',len(data),'max bits',max(data.values()).bit_length())
            hits=set()
            for w,v in data.items():
                for p in known:
                    if v%p==0:
                        hits.add(p)
                        while v%p==0: v//=p
                data[w]=v
            print('hits through 100000',len(hits),'largest residual bits',max(data.values()).bit_length())
            if m>=5:
                print('small factors',sorted(hits),'other factors',sorted(set(data.values())-{1}))
        print('maximal possible multiplicity in characteristic p for p <= 100:')
        print({p:max([2+w.count('0',0,len(w)-len(w.lstrip('0'))) for w,v in seq.items() if v%p==0],default=0) for p in primes(100)})
        print('first twenty good primes above 419', [p for p in primes(2000) if p>419 and p not in known][:20])

if __name__=='__main__':
    for n in map(int,sys.argv[1:]): verify(n)
