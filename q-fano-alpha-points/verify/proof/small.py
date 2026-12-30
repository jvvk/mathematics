from itertools import combinations
import signal
signal.alarm(20)
points = range(1,16)
lines = {tuple(sorted((x,y,x^y))) for x,y in combinations(points,2)}
def partition(X, sets):
    if not X:
        yield ()
        return
    for L in sorted(sets):
        if min(X) in L and X.issuperset(L):
            for rest in partition(X.difference(L),sets):
                yield (L,)+rest
spreads=list(partition(set(points),lines))
S=spreads[0]
print('lines, spreads, first spread',len(lines),len(spreads),S)
from collections import Counter
print('intersection',Counter(len(set(S)&set(T)) for T in spreads))
print('parallelisms through first',sum(1 for _ in partition(lines.difference(S),spreads)))
def linear(col):
    m=[0]
    for x in col:
        m += [y^x for y in m]
    return tuple(m)
def bases(b):
    m=linear(b)
    if len(m)==16:
        yield m
    else:
        for p in points:
            if p not in m:
                yield from bases(b+[p])
def image(g,T):
    return tuple(sorted(tuple(sorted(g[x] for x in L)) for L in T))
stab=[g for g in bases([]) if image(g,S)==S]
others={T for T in spreads if set(S).isdisjoint(T)}
print('stabilizer',len(stab))
while others:
    T=min(others)
    orbit={image(g,T) for g in stab}
    print('orbit',len(orbit),'rep',T)
    others-=orbit
