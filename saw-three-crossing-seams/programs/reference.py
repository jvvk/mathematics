"""Independent cross-check at small widths. Ordinary vertical scan, both
sides explicit, no wirings during scan. Floor each row at 180 bits.
This is a numerical cross-check, not used by the proof."""
import sys,subprocess
from functools import lru_cache
from pathlib import Path
from collections import defaultdict
folder=Path(sys.argv[1])
_,q,G=map(int,(folder/'params').read_text().split())
P=1<<180
def ref(w,gaps,left,flip=False):
    # left=None for a singleton, or a prescribed pair of gaps.
    hor=w+6
    @lru_cache(None)
    def row(m,addleft,right):
        states=[(m,0)]
        if addleft is not None:states=[(m+((w+addleft,hor),),0)]
        for i in range(w):
            nxt=[]
            for pairs,n in states:
                ends=[];keep=[]
                for a,b in pairs:
                    if a in [i,hor] and b in [i,hor]:break
                    if a in [i,hor]:ends.append(b)
                    elif b in [i,hor]:ends.append(a)
                    else:keep.append((a,b))
                else:
                    if len(ends)==2:nxt.append((tuple(keep+[tuple(ends)]),n+1))
                    elif len(ends)==1:
                        for j in (i,hor):nxt.append((tuple(keep+[(ends[0],j)]),n+1))
                    else:
                        nxt.append((pairs,n));nxt.append((pairs+((i,hor),),n+1))
            states=nxt
        out=[]
        for pairs,n in states:
            if any(hor in e for e in pairs)!=(right is not None):continue
            def fix(i):return i if i!=hor else w+3+right
            out.append((tuple(sorted(tuple(sorted((fix(a),fix(b)))) for a,b in pairs)),n))
        return out
    top=0 if not gaps else sum(gaps)
    targets=[0] if not gaps else [0,gaps[0],top]
    v={((),0,0):P}
    for y in range(-140,top+141):
        r=targets.index(y) if y in targets else None
        u=defaultdict(int)
        for (s,l,k),val in v.items():
            if l==0:opts=[None,0]
            elif not left or l==3:opts=[None]
            else:opts=[None] if k>1 else [l]
            for a in opts:
                ll=l+(a is not None)
                t=(left[l] if left and l<2 else 0) if a is not None else max(k-1,0)
                for p,n in row(s,a,r):
                    term=val*q**n>>(64*n)
                    if term:u[p,ll,t]+=term
        v=u
    row.cache_clear()
    z=0
    for (s,l,k),val in v.items():
        if l!=(3 if left else 1) or any(min(e)<w for e in s):continue
        edges=dict((i-w,j-w) for a,b in s for i,j in [(a,b),(b,a)])
        if left:
            # Input is bottom type. Follow the exposed path to the right.
            if flip:
                f=lambda a:2-a if a<3 else a
                edges={f(i):f(j) for i,j in edges.items()}
            path=[0,edges[0]]
            if path[-1] in (1,2):path.extend([3-path[-1],edges[3-path[-1]]])
            if path[-1]!=3:continue
            if len(path)==2 and edges[1]==2:continue
        elif edges[0]!=3:continue
        z+=val
    return z
for w in range(1,6):
    table=[]
    for t in (1,2):
        table.append({(int(i),int(j)):int(val) for _,i,j,b,val in map(str.split,(folder/f't{w}-{t}').read_text().splitlines())})
    for g in [(),(1,1),(1,2),(3,1),(2,4)]:
        z=ref(w,g,None)
        lo,hi=[a[g or (0,0)]*(P>>57) for a in table]
        assert lo<=z<=hi,(w,g,lo,z,hi)
    print('single and triple',w,'OK',flush=True)
for w in range(1,5):
    v=[0,1<<56,0,0]
    lines=subprocess.check_output(['./kernel',str(w),'2',str(q)],input=''.join(' '.join(map(str,[i]+v))+'\n' for i in [0,1]),text=True).splitlines()
    for j in range(4):
        g=(j//2+1,j%2+1)
        # Second summand is the reflected input, reflected output top type.
        # Evaluate top input directly via relabelling left in a second scan.
        z=ref(w,g,(1,2))+ref(w,g,(2,1),True)
        lo,hi=[int(line.split()[j])*(P>>56) for line in lines]
        assert lo<=z<=hi,(w,g,lo,z,hi)
    print('strip',w,'OK',flush=True)
