from collections import Counter
from independent_histories import states_for,occupancy,graph,involute,unfold,fold_back,sorted_path

h=((0,0,1),(1,0,0),(1,0,0),(0,1,0))
states=states_for(h,1)
adj,edges,comps,doubles=graph(occupancy(states),[e[1:] for e in h])
literal=[]
for a,b,flip,mark in edges:
    t,x=a; tt,y=b
    if tt==t+1 and x==y and x!=0 and h[t][1]==h[t][2]: continue
    literal.append((a,b))
degree=Counter({v:0 for v in adj})
for a,b in literal: degree[a]+=1; degree[b]+=1
print('literal wall-loop rule witness: k=2,n=2,S={1,4},p=(1 4),q=(2)(3)')
print('history (red=0,blue=1):',h)
print('literal vertex degrees:',sorted(degree.items()))
print('with all stationary-singleton vertical edges: degrees=',sorted(set(map(len,adj.values()))),', cycles=',len(comps),', marks=',sum(e[3] for e in edges),sep='')

# Lift nontrivial wall behavior to arbitrary m by parking upper particles at 2..m.
total=0
for m in range(1,9):
    staging=tuple((c,x,x+1) for c in (0,1) for x in range(m-1,0,-1))
    unstaging=tuple((c,y,x) for c,x,y in reversed(staging))
    for loops in (1,3,9):
        core=((0,0,1),)+((1,0,0),)*loops+((0,1,0),(1,0,1))+((0,0,0),)*loops+((1,1,0),)
        h=staging+core+unstaging
        hh,typ,data=involute(h,m)
        assert typ=='B' and involute(hh,m)[0]==h
        assert (-1)**sum(c==0 for c,x,y in hh)==-(-1)**sum(c==0 for c,x,y in h)
        total+=1
    for loops in (2,4,10):
        core=((0,0,1),)+((1,0,0),)*loops+((0,1,0),)
        h=staging+core+unstaging
        hh,typ,data=involute(h,m)
        assert typ=='C' and hh==h
        w=unfold(data,m); assert fold_back(w,m)==h
        sorted_path(w,m)
        total+=1
print(f'targeted wall tests: {total} histories, m=1..8, odd mark counts 1,3,9 and even mark counts 2,4,10; B sign/inverse and C unfolding/sorting inverse: failures=0')
