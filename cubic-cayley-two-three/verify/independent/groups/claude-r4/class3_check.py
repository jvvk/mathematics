"""Independent check of cubic round 4: odd-order class-3 kernels of index 6 from presentations (sympy Todd-Coxeter).
Hypotheses verified from permutations: N = <u,v> normal, index 6, |N| odd, class exactly 3 (weight-4 commutators of
generators trivial, some weight-3 nontrivial), N' a p-group. Hamiltonicity of the coset graph X = Cos(G,<b>,a) by own
Posa rotation search, CP-SAT fallback; cycles walk-checked. Random (2,3) generating pairs (exhaustive if small)."""
import sys, os, random, time, functools
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'claude-r3'))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'claude-r2'))
from class2_sat import build, mul, closure, inv, comm
from a5_posa import posa
from ortools.sat.python import cp_model as cp
def coset_graph(a, b, e):
    b2 = mul(b, b); G = closure([a, b], e)
    rep = {g: min(g, mul(g, b), mul(g, b2)) for g in G}
    V = sorted(set(rep.values())); idx = {v: i for i, v in enumerate(V)}; adj = [set() for _ in V]
    for v in V:
        for g in (v, mul(v, b), mul(v, b2)):
            w = idx[rep[mul(g, a)]]; adj[idx[v]].add(w); adj[w].add(idx[v])
    return [sorted(s) for s in adj]
def hamX(adj):
    for seed in range(20):
        p = posa(adj, random.Random(seed), 4_000_000)
        if p:
            assert len(set(p)) == len(adj) and all(p[(i+1) % len(p)] in adj[p[i]] for i in range(len(p)))
            return 'HAM'
    md = cp.CpModel(); lits = []
    for u in range(len(adj)):
        for w in adj[u]: lits.append((u, w, md.NewBoolVar('')))
    md.AddCircuit(lits); s = cp.CpSolver(); s.parameters.max_time_in_seconds = 600; s.parameters.num_workers = 6
    r = s.Solve(md)
    return 'HAM' if r in (cp.OPTIMAL, cp.FEASIBLE) else {cp.INFEASIBLE: 'NONHAM'}.get(r, 'UNKNOWN')
def isprimepower(n):
    if n == 1: return True
    p = next(d for d in range(2, n+1) if n % d == 0)
    while n % p == 0: n //= p
    return n == 1
def check(name, eps, rels_fn, k=4, exhaustive_below=0, rnd=random.Random(11)):
    t0 = time.time(); pa, pb, n = build(eps, rels_fn); e = tuple(range(n))
    word = lambda seq: functools.reduce(mul, seq, e)
    pbe = pb if eps == 1 else inv(pb)
    u = word([pb, pa, inv(pbe), pa]); v = word([mul(pb, pb), pa, inv(mul(pbe, pbe)), pa])
    S = [u, v]; N = closure(S, e)
    normal = all(mul(mul(inv(g), x), g) in N for g in (pa, pb) for x in S)
    c2 = [comm(s, t) for s in S for t in S]; c3 = [comm(c, w) for c in c2 for w in S]; c4 = [comm(c, w) for c in c3 for w in S]
    cls = 'class<=3' if all(c == e for c in c4) else 'class>3'
    exact3 = any(c != e for c in c3)
    gensD = list(c2)                                  # N' = normal closure in N of [u,v]
    while True:
        Nd = closure(gensD, e)
        new = [mul(mul(inv(s_), x), s_) for x in gensD for s_ in S + [inv(t) for t in S]]
        new = [x for x in new if x not in Nd]
        if not new: break
        gensD += new
    info = f"|G|={n} |N|={len(N)} idx={n//len(N)} normal={normal} odd={len(N)%2==1} {cls} exact3={exact3} |N'|={len(Nd)} p-group={isprimepower(len(Nd))}"
    Gl = list(closure([pa, pb], e))
    invs = [x for x in Gl if x != e and mul(x, x) == e]; tris = [x for x in Gl if x != e and mul(x, mul(x, x)) == e]
    res = {}; cnt = 0; tries = 0
    ex = n <= exhaustive_below
    pairs = ((x, y) for x in invs for y in tris) if ex else iter(lambda: (rnd.choice(invs), rnd.choice(tris)), None)
    for x, y in pairs:
        tries += 1
        if not ex and (cnt >= k or tries > 20000): break
        if len(closure([x, y], e)) != n: continue
        cnt += 1; r = hamX(coset_graph(x, y, e)); res[r] = res.get(r, 0) + 1
    print(f"{name:32s} {info} {'exhaustive' if ex else 'random'} pairs={cnt} {res} {time.time()-t0:.0f}s", flush=True)
if __name__ == '__main__':
    z = lambda u, v: u**-1*v**-1*u*v
    c = lambda x, y: x**-1*y**-1*x*y
    def rel(q, qv=None, extra=lambda u, v: []):
        def f(u, v):
            zz = z(u, v); w3 = [c(zz, u), c(zz, v)]
            return [u**q, v**(qv or q), (u*v)**(qv or q)] + [c(w, x) for w in w3 for x in (u, v)] + extra(u, v)
        return f
    # smaller class-3 quotients: kill one weight-3 direction (normal closure taken by the presentation)
    check('q=5, [z,v]=1 added', 1, rel(5, extra=lambda u, v: [c(z(u, v), v)]), exhaustive_below=0)
    check('q=7, [z,v]=1 added', 1, rel(7, extra=lambda u, v: [c(z(u, v), v)]))
    check('q=3 (u^9), [z,v]=1 added', 1, rel(9, extra=lambda u, v: [c(z(u, v), v)]))
    check('q=5 free class-3 exp-5', 1, rel(5))
    check('q=5 free class-3 exp-5, eps=-1', -1, rel(5))
    check('q=3 (u^9) class-3', 1, rel(9))
