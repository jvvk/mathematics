"""Explicit fractional design containing eight weight-one geometric stars."""
from itertools import combinations
from collections import Counter
import signal

signal.alarm(30)
if not __debug__:
    raise SystemExit("Assertions are required")

def span(columns):
    values = [0]
    for c in columns:
        values += [x ^ c for x in values]
    return values

def plane(a,b,c):
    p = frozenset(span([a,b,c]))
    assert len(p) == 8
    return p

def lines(p):
    return [(a,b,a^b) for a,b in combinations(sorted(p-{0}),2) if b < (a^b)]

# The seven columns encode a linear lift of J on each quotient.
stars = {
    1: [0,4,6,16,24,64,96],
    2: [4,0,5,32,72,40,120],
    8: [16,32,67,0,17,34,119],
   11: [20,36,69,48,80,99,16],
   52: [94,83,20,68,4,16,88],
   55: [90,84,17,72,79,80,8],
   61: [78,65,94,93,21,88,13],
   62: [74,69,91,88,94,24,86],
}
V = set(range(128))
directions = plane(3,9,53)
assert set(stars) == {1^x for x in directions}
forced = {directions}
for p,columns in stars.items():
    J = span(columns)
    assert J[p] in {0,p}
    assert all((J[J[x]] ^ J[x] ^ x) in {0,p} for x in V)
    prescribed = {plane(p,x,J[x]) for x in V-{0,p}}
    assert len(prescribed) == 21
    for b,c in combinations(prescribed,2):
        space = {x^y for x in b for y in c}
        assert len(space) == 32 and sum(d <= space for d in prescribed) == 5
    forced.update(prescribed)

used = {l for t in forced for l in lines(t)}
assert len(forced) == 141 and len(used) == 7*len(forced)
planes = {plane(a,b,c) for a,b,c in combinations(V-{0},3) if a^b != c}
assert len(planes) == 11811
available = {t:lines(t) for t in planes if used.isdisjoint(lines(t))}
degree = Counter(l for ls in available.values() for l in ls)
profile = Counter(tuple(sorted(degree[l] for l in ls)) for ls in available.values())
weight = {t:6 for t in forced}
for t,ls in available.items():
    weight[t] = 1 if any(degree[l]==6 for l in ls) else 2
total = Counter()
for t,w in weight.items():
    for l in lines(t):
        total[l] += w
assert len(total) == 2667 and set(total) == set(lines(V))
assert set(total.values()) == {6}
print("centers",sorted(stars))
print("unit planes",len(forced),"available",len(available))
print("line degrees",sorted(Counter(degree.values()).items()))
print("plane profiles",sorted(profile.items()))
print("line totals in sixths",sorted(Counter(total.values()).items()))
print("PASS")
