"""A5 x L_q, q = 5, 7: coset graph X = Cos(G,<b>,a) built from the group (cosets g<b>, edge g<b> ~ ga<b>), CP-SAT on X.
Hamiltonicity of X is equivalent to that of the Cayley graph (triangle expansion; standard, re-derived in route-r1)."""
import sys, os, random
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a5_sat import product, comp_perm, comp_L, A5, generated
from ortools.sat.python import cp_model as cp
def coset_ham(els,mul,a,b):
    b2=mul(b,b); rep={}
    for g in els:
        c=min(g,mul(g,b),mul(g,b2)); rep[g]=c
    V=sorted(set(rep.values())); idx={v:i for i,v in enumerate(V)}
    E=set()
    for v in V:
        for g in (v,mul(v,b),mul(v,b2)):
            w=rep[mul(g,a)]; E.add(tuple(sorted((idx[v],idx[w]))))
    md=cp.CpModel(); lits=[]
    for u,w in E:
        lits.append((u,w,md.NewBoolVar(''))); lits.append((w,u,md.NewBoolVar('')))
    md.AddCircuit(lits); s=cp.CpSolver(); s.parameters.max_time_in_seconds=600; s.parameters.num_workers=6
    r=s.Solve(md)
    if r in (cp.OPTIMAL,cp.FEASIBLE):
        nxt={u:w for u,w,l in lits if s.Value(l)}; seen={0}; u=nxt[0]
        while u!=0: assert u not in seen; seen.add(u); u=nxt[u]
        assert len(seen)==len(V); return len(V),len(E),'HAM'
    return len(V),len(E),{cp.INFEASIBLE:'NONHAM'}.get(r,'UNKNOWN')
for q in (5,7):
    els,mul,e=product(comp_perm(A5), comp_L(q,2)); n=len(els); rnd=random.Random(q)
    inv=[x for x in els if x!=e and mul(x,x)==e]; tri=[x for x in els if x!=e and mul(x,mul(x,x))==e]
    done=0
    while done<2:
        a,b=rnd.choice(inv),rnd.choice(tri)
        if not generated([a,b],mul,e,n): continue
        done+=1; print(f'A5 x L_{q} |G|={n}', coset_ham(els,mul,a,b), flush=True)
