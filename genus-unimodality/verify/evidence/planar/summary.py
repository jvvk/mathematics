import sys as _sysO
if _sysO.flags.optimize:
    raise SystemExit("run without -O: the checks use assert")
from fractions import Fraction
from collections import defaultdict
def group(t):
    return 'edits' if 'edit' in t else 'atlas' if t.startswith('G') else 'extra'
data=defaultdict(list)
for row in open('darts.out'):
    t,*rest=row.split()
    n,d,tot,*b=map(int,rest)
    start=next(i for i,x in enumerate(b) if x)
    a=b[start:]
    assert sum(a)==tot and min(a)>0
    m=Fraction(sum(i*x for i,x in enumerate(a)),tot)
    var=Fraction(sum(i*i*x for i,x in enumerate(a)),tot)-m*m
    lc=all(y*y>x*z for x,y,z in zip(a,a[1:],a[2:]))
    p=a.index(max(a))
    assert a[:p]==sorted(a[:p]) and a[p:]==sorted(a[p:],reverse=True)
    data[group(t)].append((t,tot,start,d,var/n,lc))
for k,x in data.items():
    print(k,'cases',len(x),'rotations',sum(r[1] for r in x),'positive min',sum(r[2]>0 for r in x),'d range',min(r[3] for r in x),max(r[3] for r in x),'non-strict-LC',sum(not r[5] for r in x))
    if k=='atlas':
        print('kappa=2',sum(r[0].endswith('k2') for r in x),'var/n range',min(r[4] for r in x),max(r[4] for r in x))
