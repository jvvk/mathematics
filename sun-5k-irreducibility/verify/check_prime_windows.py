"""Exact prime gaps used in the explicit factor bound and sample certificates.
The general proof uses the single sieve result, not the sample indices.
"""
from math import isqrt

LIMIT = 1000000
prime = bytearray([1])*(LIMIT+1)
prime[0:2] = bytes(2)
for p in range(2, isqrt(LIMIT)+1):
    if prime[p]:
        prime[p*p::p] = bytes((LIMIT-p*p)//p+1)
primes = [p for p in range(2,LIMIT+1) if prime[p]]
gap = max((b-a,a,b) for a,b in zip(primes,primes[1:]))
if gap[0] > 114 or primes[-1] <= 800000:
    raise ArithmeticError(gap)
print('Maximum gap and endpoints:',gap,'Last prime:',primes[-1])


def certificate(n):
    bound = n//2
    for p in reversed(primes):
        if p <= 160 or p*p <= 5*n:
            break
        k,t = divmod(n,p)
        if not k or 5*t <= p or 5*t+4 >= 2*p:
            continue
        if bound < p-4 and t+4*k < bound:
            bound = t+4*k
            yield p,k,t,bound


if __name__ == '__main__':
    for n in [140237, 156250, 195312, 200000]:
        steps = list(certificate(n))
        print(n, 'last bound:',steps[-1][-1], 'steps:',len(steps))
        if n == 140237:
            print('For N=140237 the steps (p,k,t,new bound) are',steps)
