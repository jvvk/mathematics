"""An exact fractional completion of four prescribed alpha stars."""
import signal
from collections import Counter
from itertools import combinations

signal.alarm(30)
if not __debug__:
    raise SystemExit("Assertions are required")

def table(columns):
    span = [0]
    for x in columns:
        span += [y ^ x for y in span]
    return span

def plane(x,y,z):
    p = tuple(sorted(table((x,y,z))[1:]))
    assert len(set(p)) == 7 and 0 not in p
    return p

def lines(p):
    return [(x,y,x^y) for x,y in combinations(p,2) if y < (x^y)]

# Point and seven columns giving a lift of J.
operators = [
 (1, [0,4,6,16,24,64,96]),
 (2, [4,0,5,32,72,40,120]),
 (8, [16,32,67,0,17,34,119]),
 (11,[20,36,69,48,80,99,16]),
]
forced = set()
for point, columns in operators:
    J = table(columns)
    assert J[point] in (0,point)
    assert all(J[J[x]] ^ J[x] ^ x in (0,point) for x in range(128))
    star = {plane(point,x,J[x]) for x in range(1,128) if x != point}
    assert len(star) == 21
    forced.update(star)

# Six changes of basis for expanding the list compactly. Completeness
# of this group is not needed because we check every line at the end.
maps = [table(g) for g in [
 (1,2,4,11,21,38,66), (1,2,4,8,17,34,68),
 (1,2,6,8,24,32,96), (1,2,5,8,16,40,80),
 (1,8,16,2,4,32,65), (2,1,4,8,32,16,72),
]]
assert all(len(set(g)) == 128 for g in maps)

# Each record gives a binary basis x,y,z and the numerator over 34.
seeds = [
 (3,9,52,16), (3,9,53,2), (3,9,64,1), (3,12,49,10), (3,12,53,16),
 (3,12,80,1), (3,16,36,1), (3,16,37,1), (3,16,65,2), (3,16,68,5),
 (3,16,100,3), (3,16,101,1), (3,53,64,1), (4,16,32,14), (4,16,33,3),
 (4,16,34,2), (4,16,35,1), (4,16,96,1), (4,16,106,1), (4,18,33,2),
 (4,18,41,2), (4,18,64,1), (4,18,97,5), (4,18,106,6), (4,24,43,6),
 (4,24,64,1), (4,24,72,4), (4,24,73,5), (4,49,64,5), (4,56,80,1),
 (4,56,81,4), (4,56,88,2), (4,57,80,6), (4,57,88,7), (4,57,90,2),
 (12,49,64,2), (12,49,69,2), (12,53,65,4),
]
weights = {}
for x,y,z,w in seeds:
    todo = [plane(x,y,z)]
    while todo:
        p = todo.pop()
        if p in weights:
            assert weights[p] == w
            continue
        weights[p] = w
        todo.extend(tuple(sorted(g[i] for i in p)) for g in maps)

all_lines = set(lines(range(1,128)))
used = {l for p in forced for l in lines(p)}
assert len(used) == 7*len(forced)
# Independently generate all 3-spaces from independent triples.
planes = {plane(a,b,c) for a,b,c in combinations(range(1,128),3) if a^b != c}
available = {p for p in planes if used.isdisjoint(lines(p))}
assert len(planes) == 11811 and len(all_lines) == 2667
assert set(weights) == available and min(weights.values()) > 0
total = Counter()
for p in forced:
    total.update(lines(p))
for l in total:
    total[l] *= 34
for p,w in weights.items():
    for l in lines(p):
        total[l] += w
assert set(total) == all_lines and set(total.values()) == {34}
print("centers", [x for x,_ in operators])
print("prescribed planes",len(forced),"remaining lines",len(all_lines-used))
print("available planes",len(weights),"numerator frequencies",sorted(Counter(weights.values()).items()))
print("line totals",sorted(Counter(total.values()).items()))
print("PASS")
