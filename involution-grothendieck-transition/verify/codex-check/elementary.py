from check import *
from extra import dominant_product
from itertools import combinations

D=Data(7);count=0;fail=[]
for ui,u in enumerate(D.vs):
    for xi in D.up[ui]:
        x=D.vs[xi]
        for d in range(6):
            ua=u[d]<u[d+1];xa=x[d]<x[d+1]
            tu=D.idx[theta(u,d)];tx=D.idx[theta(x,d)]
            if ua==xa:ok=tx in D.up[tu]
            elif ua and not xa:ok=xi in D.up[tu] and tx in D.up[ui]
            else:continue
            count+=1
            if not ok:fail.append((u,x,d))
print(json.dumps({'lifting_N':7,'comparisons':count,'failures':fail}))
FAILED[0]+=len(fail)
count=0;fail=[]
D=Data(6)
for vi,v in enumerate(D.vs):
    for gi,g in enumerate(D.vs):
        for bits in range(1<<6):
            S=[a for a in range(6) if bits>>a&1]
            if any(v[a] not in S for a in S) or any(v[a]!=g[a] for a in range(6) if a not in S):continue
            vr=tuple(S.index(v[a]) for a in S);gr=tuple(S.index(g[a]) for a in S)
            rhs=rank(gr)-rank(vr)
            for t in range(6):
                if t not in S:rhs+=sum(g[a]>v[t] for a in range(t))-sum(v[a]>v[t] for a in range(t))
            count+=1
            if rank(g)-rank(v)!=rhs:fail.append((v,g,S))
print(json.dumps({'restriction_length_N':6,'comparisons':count,'failures':fail}))
FAILED[0]+=len(fail)
count=0;fail=[]
for s in range(4):
    N=2*s+2;D=Data(N)
    v=tuple(range(2*s-1,-1,-1))+(2*s+1,2*s);vi=D.idx[v];j=2*s;k=j+1
    z=[None]*N
    for i in range(s):z[i]=2*s-i;z[2*s-i]=i
    z[s]=k;z[k]=s;zi=D.idx[tuple(z)]
    R=D.region(vi,{D.idx[tau(v,i,j)] for i in range(s,2*s)})
    if diff(D.cs[zi],D.cs[vi])!=R:fail.append(('support',s))
    for x in D.vs:
        if all(s<=x[i]<=j for i in range(s)) and x[k] in set(range(s,j+1))-{x[i] for i in range(s)}:
            count+=1
            if diff(D.cs[zi],cuts(x)) is None:fail.append(('bound',s,x))
print(json.dumps({'terminal_bound_s':[0,1,2,3],'matchings':count,'failures':fail}))
FAILED[0]+=len(fail)
# Recompute the proof's entire finite core table, without reusing printed entries.
rows=[]
for st,j in [('3214',4),('43215',5),('32154',4),('42513',3),('546213',3),('351624',4),('532614',4),('432165',5)]:
    v=tuple(int(a)-1 for a in st);k=v[j-1];r=rank(v);gs={g for i in range(j-1) if rank(g:=tau(v,i,j-1))==r+1}
    ac=[i+1 for i in range(j-1) if v[i]<k and not any(v[i]<v[t]<k for t in range(i+1,j-1))]
    desc={d+1:sorted(''.join(str(a+1) for a in g) for g in gs if g[d]>g[d+1]) for d in range(len(v)-1) if not({d,d+1}&{j-1,k}) and v[d]>v[d+1] and v[d]!=d+1}
    rows.append({'v':st,'j':j,'active':ac,'G':sorted(''.join(str(a+1) for a in g) for g in gs),'d_H':desc})
print(json.dumps({'core_table':rows}))
sys.exit(1 if FAILED[0] else 0)
