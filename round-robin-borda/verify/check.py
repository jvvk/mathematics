"""Exact independent tests. Python 3 standard library. Run without -O."""
from fractions import Fraction as F
from itertools import product, permutations
from math import factorial
from collections import Counter

def profile_histogram(n, m, w):
    # Each ranking is a sequence of item labels, best first.
    ranks = list(permutations(range(m)))
    hist = Counter()
    for profile in product(ranks, repeat=n):
        taken = set()
        for agent in w:
            for index, item in enumerate(profile[agent]):
                if item not in taken:
                    taken.add(item)
                    hist[m-index] += 1
                    break
    assert sum(hist.values()) == m * factorial(m)**n
    return hist

def analytic(n, w, t=F(1)):
    x = [F(1)] * n
    v = F(0)
    normalizer = F(1)
    for i, r in zip(w, range(len(w), 0, -1)):
        x[i] *= r / (r+t)
        v += x[i]
        normalizer *= (r+t) / r
    return normalizer*v

def direct_tests():
    total = 0
    for n,m in [(2,5),(3,4),(4,3)]:
        policies = list(product(range(n), repeat=m))
        results = {w:profile_histogram(n,m,w) for w in policies}
        total += len(policies) * factorial(m)**n
        for t in [F(1),F(1,2),F(2),F(7,3)]:
            score = {1:F(1)}
            for q in range(1,m):
                score[q+1] = score[q]*(q+t)/q
            values = {w:sum(h[q]*score[q] for q in score)/factorial(m)**n
                      for w,h in results.items()}
            assert all(analytic(n,w,t)==v for w,v in values.items())
            high = max(values.values())
            assert {w for w,v in values.items() if v==high} == rotations(n,m)
        print(f'{n} agents, {m} items: {len(policies)} words x {factorial(m)**n} profiles, 4 scores OK')
    print(f'{total:,} direct word/profile pairs')

def rotations(n,m):
    return {tuple(p[i%n] for i in range(m)) for p in permutations(range(n))}

def integer_tests(n,m):
    # Independent suffix recursion (KNW Lemma 1) scaled by r! at size r.
    best, winners = -1, set()
    def visit(w, u):
        nonlocal best, winners
        if len(w)==m:
            v = sum(u)
            if v > best:
                best, winners = v, {w}
            elif v == best:
                winners.add(w)
            return
        r = len(w)+1
        for i in range(n):
            y = [(r+1)*x for x in u]
            y[i] = r*factorial(r) + r*u[i]
            visit((i,)+w,y)
    visit((),[0]*n)
    assert winners == rotations(n,m)
    assert F(best,factorial(m)) == analytic(n,next(iter(winners)))
    return n**m

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    direct_tests()
    cases = [(n,m) for n,k in enumerate([0,15,17,11,9,8,7]) if n for m in range(k+1)]
    print(f'{sum(integer_tests(n,m) for n,m in cases):,} words across {len(cases)} sizes, exact optimizer sets OK')
    for w in ('ABCABC','ABCCBA','ABACBC'):
        print(w,analytic(3,tuple('ABC'.index(i) for i in w)))
