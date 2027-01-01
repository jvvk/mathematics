"""Independent numerical audit by direct pairwise dot products and
enumeration of interval growth orders. The exact proof is in verify.py."""
import math
from itertools import product
from collections import defaultdict

# Work with unrotated grid and count orders even when some subsets are
# absent from a real path. Read an interval backwards by deleting ends.
pfx=defaultdict(set)
for choices in product((0,1),repeat=11):
    p,q=1,12
    visited=[(p,q)]
    for left in choices:
        if left:p+=1
        else:q-=1
        visited.append((p,q))
    s=max(a for a,b in visited if b==12)
    pfx[s].update(visited)
r=math.sqrt(3)
cases=[
({0:2,2:5,13:3,14:2},6),
({0:2,1:2,2:6,12:6,13:6},7),
({0:1,2:1+r/2,12:1,14:1-r/2},2),
({2:17,13:6,14:5},21),
({2:3,12:2,13:3},5),
({2:12,12:7,18:1},18)]
for idx,(w,t) in enumerate(cases):
    f=[0.]*24
    for k,val in w.items():
        for delta,s in [(-6,1),(0,r),(10,2)]:
            f[(k+delta)%24]+=s*val
    out=[]
    for sign in (1,-1):
        ranges=[(1,2),(3,12)] if sign==1 else [(1,1),(2,2),(3,12)]
        l,h=ranges[idx//3 if sign==1 else idx%3]
        a=[f[(sign*j)%24] for j in range(13)]
        a[12]=t if sign==1 else f[12]-t
        intervals=set().union(*(pfx[k] for k in range(l,h+1)))
        def norm(p,q):
            return sum(a[j]*a[k]*math.cos(math.pi*(j-k)/12)
                for j in range(p,q+1) for k in range(p,q+1))
        peak=max(norm(*v) for v in intervals)
        out.append(round(peak,9))
        assert peak<=(math.cos(math.pi/12)*sum(w.values()))**2+1e-10
    print(idx+1,*out)
