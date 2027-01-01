"""Covers D/L of K4 (D = Z^3 + Z(1/2,1/2,1/2) in square coords, doubled), types P,B,F; CP-SAT Hamilton cycle on X."""
import itertools, sys
from ortools.sat.python import cp_model as cp
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

def build(m,kind):
    M=2*m
    extra={'P':[],'B':[(m,m,m)],'F':[(m,m,0),(0,m,m),(m,0,m)]}[kind]
    def canon(t):
        t=tuple(c%M for c in t); best=t
        for k in range(1,len(extra)+1):
            for S in itertools.combinations(extra,k):
                u=tuple((t[i]+sum(s[i] for s in S))%M for i in range(3)); best=min(best,u)
        return best
    z=(2,0,0);x=(-1,-1,1);y=(-1,1,1);o=(0,0,0)
    vol={(0,1):o,(1,2):o,(2,3):o,(3,0):z,(0,2):x,(1,3):y}
    for (u,v),t in list(vol.items()):vol[(v,u)]=tuple(-c for c in t)
    # BFS from (0,0)
    start=(0,(0,0,0));seen={start};fr=[start];E=set()
    while fr:
        i,t=fr.pop()
        for j in range(4):
            if j==i:continue
            w=(j,canon(tuple(t[k]+vol[(i,j)][k] for k in range(3))))
            E.add(frozenset([(i,t),w]))
            if w not in seen:seen.add(w);fr.append(w)
    return seen,E
def ham(V,E):
    idx={v:n for n,v in enumerate(V)};md=cp.CpModel();lits=[]
    for e in E:
        u,v=tuple(e)
        lits.append((idx[u],idx[v],md.NewBoolVar('')));lits.append((idx[v],idx[u],md.NewBoolVar('')))
    md.AddCircuit(lits);s=cp.CpSolver();s.parameters.max_time_in_seconds=600;s.parameters.num_workers=4
    r=s.Solve(md)
    if r in (cp.OPTIMAL,cp.FEASIBLE):
        nxt={u:v for u,v,l in lits if s.Value(l)};seen={0};u=nxt[0]
        while u!=0:assert u not in seen;seen.add(u);u=nxt[u]
        assert len(seen)==len(V);return 'HAM'
    return {cp.INFEASIBLE:'NONHAM'}.get(r,'UNKNOWN')
if __name__=='__main__':
    for m in [int(a) for a in sys.argv[1:]]:
        for kind in 'PB'+('F' if m%2==0 else ''):
            V,E=build(m,kind);n=len(V);exp={'P':8,'B':4,'F':2}[kind]*m**3
            assert all(sum(1 for e in E if v in e)==3 for v in list(V)[:50])
            print(m,kind,n,'expected',exp,ham(V,E) if n==exp else 'SIZE-MISMATCH',flush=True)
