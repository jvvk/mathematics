"""Independent check of cubic round 1 Theorem A: groups V x| A4 (V abelian) and C_k x A4,
random generating pairs (a,b), |a|=2, |b|=3; CP-SAT Hamilton cycle on Cay(G,{a,b,b^-1}) directly."""
import itertools, random, sys
from ortools.sat.python import cp_model as cp

if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

def mat_mul(A,B):return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)) for i in range(3))
def perm_sign_mats():
    I=((1,0,0),(0,1,0),(0,0,1))
    D=[I,((1,0,0),(0,-1,0),(0,0,-1)),((-1,0,0),(0,1,0),(0,0,-1)),((-1,0,0),(0,-1,0),(0,0,1))]
    T=((0,0,1),(1,0,0),(0,1,0))
    return D,T
def closure(gens):
    I=((1,0,0),(0,1,0),(0,0,1)); S={I}; fr=[I]
    while fr:
        x=fr.pop()
        for g in gens:
            y=mat_mul(x,g)
            if y not in S:S.add(y);fr.append(y)
    return sorted(S)

def group(kind,m):
    """elements (v, M) with v in (Z/m)^3, M in image of A4; product (v,M)(w,N)=(v+Mw, MN)."""
    D,T=perm_sign_mats()
    if kind=='signed':mats=closure([D[1],T])          # faithful A4, V = Z_m^3 signed-perm module
    elif kind=='c3':                                   # A4 -> C3 cycling coordinates; keep A4 by tagging
        mats=None
    if kind=='signed':
        assert len(mats)==12
        els=[(v,M) for v in itertools.product(range(m),repeat=3) for M in mats]
        def mul(x,y):
            (v,M),(w,N)=x,y
            Mw=tuple(sum(M[i][k]*w[k] for k in range(3)) for i in range(3))
            return (tuple((v[i]+Mw[i])%m for i in range(3)),mat_mul(M,N))
        e=((0,0,0),((1,0,0),(0,1,0),(0,0,1)))
        return els,mul,e
    if kind=='cxA4':                                   # C_m x A4 (A4 as signed-perm matrices)
        mats=closure([D[1],T])
        els=[(c,M) for c in range(m) for M in mats]
        mul=lambda x,y:((x[0]+y[0])%m,mat_mul(x[1],y[1]))
        return els,mul,(0,((1,0,0),(0,1,0),(0,0,1)))
    if kind=='c3mod':                                  # V=Z_m^3 with V4 acting trivially, T cycling; G=V x| A4
        mats=closure([D[1],T])
        def act(M,w):                                  # image of M in C3 = pattern of |M|
            P=tuple(tuple(abs(M[i][j]) for j in range(3)) for i in range(3))
            return tuple(sum(P[i][k]*w[k] for k in range(3)) for i in range(3))
        els=[(v,M) for v in itertools.product(range(m),repeat=3) for M in mats]
        def mul(x,y):
            (v,M),(w,N)=x,y; Mw=act(M,w)
            return (tuple((v[i]+Mw[i])%m for i in range(3)),mat_mul(M,N))
        return els,mul,((0,0,0),((1,0,0),(0,1,0),(0,0,1)))

def order(x,mul,e):
    k,y=1,x
    while y!=e:y=mul(y,x);k+=1
    return k
def generated(gens,mul,e,n):
    S={e};fr=[e]
    while fr:
        x=fr.pop()
        for g in gens:
            y=mul(x,g)
            if y not in S:S.add(y);fr.append(y)
    return len(S)==n
def ham(els,mul,a,b):
    idx={x:i for i,x in enumerate(els)}; b2=mul(b,b)
    arcs=set()
    for x in els:
        for g in (a,b,b2):arcs.add((idx[x],idx[mul(x,g)]))
    md=cp.CpModel(); lits=[]
    for (u,v) in arcs:
        lits.append((u,v,md.NewBoolVar('')))
    md.AddCircuit(lits)
    s=cp.CpSolver(); s.parameters.max_time_in_seconds=300; s.parameters.num_workers=4
    r=s.Solve(md)
    if r in (cp.OPTIMAL,cp.FEASIBLE):
        # independent walk check of the returned cycle
        nxt={u:v for u,v,l in lits if s.Value(l)}
        seen={0};u=nxt[0]
        while u!=0:assert u not in seen;seen.add(u);u=nxt[u]
        assert len(seen)==len(els);return 'HAM'
    return {cp.INFEASIBLE:'NONHAM'}.get(r,'UNKNOWN')

if __name__=='__main__':
    rnd=random.Random(1)
    cases=[('signed',m) for m in (2,3,4,5,6)]+[('c3mod',m) for m in (2,3,4,5)]+[('cxA4',m) for m in (2,3,4,5,6,9)]
    tot={}
    for kind,m in cases:
        els,mul,e=group(kind,m); n=len(els)
        inv=[x for x in els if x!=e and mul(x,x)==e]; tri=[x for x in els if x!=e and order(x,mul,e)==3]
        done=0;tries=0;res=[]
        while done<8 and tries<3000:
            tries+=1; a=rnd.choice(inv); b=rnd.choice(tri)
            if not generated([a,b],mul,e,n):continue
            done+=1; res.append(ham(els,mul,a,b))
        print(kind,m,n,'pairs',done,'tries',tries,res,flush=True)
        for r in res:tot[r]=tot.get(r,0)+1
    print('TOTAL',tot)
