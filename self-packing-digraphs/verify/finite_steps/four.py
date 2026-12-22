"""Universal local test for four Z vertices of degree three."""
from itertools import permutations, combinations
V = range(4)
def subsets(items):
    items = list(items)
    for i in range(len(items)+1):
        for s in combinations(items,i):
            yield set(s)

def good_center(F,deg,x):
    known = {v for e in F if x in e for v in e if v != x}
    # Pad any double to an outside vertex with one unused vertex.
    N = known | set(range(4,4+3-deg[x]))
    internal = {e for e in F if set(e) <= N}
    outside = set(permutations(N,2)) - set(permutations(known,2))
    for extra in subsets(outside):
        if any(sum(v in e for e in extra)>3-deg[v] for v in known):
            continue
        # Find a map of neighbors to distinct preimages in V.
        for P in permutations(V,len(N)):
            pre = dict(zip(N,P))
            if all((pre[i],pre[j]) not in F for i,j in internal|extra):
                break
        else:
            return False
    return True

tested = failed = 0
for F in subsets(permutations(V,2)):
    deg = [sum(v in e for e in F) for v in V]
    if max(deg)>3:
        continue
    tested += 1
    if not any(good_center(F,deg,x) for x in V):
        failed += 1
print("four-vertex tests",tested,"failed",failed)
import sys
if not (tested==1230 and failed==0):
    print("FAIL: expected 1230 tested, 0 failed", file=sys.stderr)
    sys.exit(1)
