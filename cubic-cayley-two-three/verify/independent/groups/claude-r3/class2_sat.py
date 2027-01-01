"""Independent check of cubic round 3: groups from presentations <a,b | a^2, b^3, R(u,v)> with u = b a b^-e a,
v = b^2 a b^-2e a (e = +1 or -1 chooses which order-6 quotient), R = class-2 / exponent relators. Todd-Coxeter (sympy)
gives the regular permutation representation. Hypotheses checked from the permutations: N = <conjugates of u, v> normal
of index 6, [s,t] central in N for generators s,t. Then CP-SAT on Cayley graphs for random or all (2,3) generating pairs."""
import sys, os, random, time
from sympy.combinatorics.free_groups import free_group
from sympy.combinatorics.fp_groups import FpGroup
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'claude-r1'))
from cay_sat import ham
F, A, B = free_group("a b")
def build(eps, rels_fn):
    u = B*A*B**(-eps)*A; v = B**2*A*B**(-2*eps)*A
    G = FpGroup(F, [A**2, B**3] + rels_fn(u, v))
    ct = G.coset_enumeration([], max_cosets=200000); ct.compress(); ct.standardize()
    n = len(ct.table)
    # columns: a, a^-1, b, b^-1 in sympy's order
    ia, ib = ct.A.index(A), ct.A.index(B)
    pa = tuple(ct.table[i][ia] for i in range(n)); pb = tuple(ct.table[i][ib] for i in range(n))
    return pa, pb, n
def mul(p, q): return tuple(q[p[i]] for i in range(len(p)))   # apply p then q (right action on cosets)
def closure(gens, e):
    S = {e}; fr = [e]
    while fr:
        x = fr.pop()
        for g in gens:
            y = mul(x, g)
            if y not in S: S.add(y); fr.append(y)
    return S
def inv(p):
    r = [0]*len(p)
    for i, x in enumerate(p): r[x] = i
    return tuple(r)
def comm(x, y): return mul(mul(mul(inv(x), inv(y)), x), y)
def check(name, eps, rels_fn, mode='random', k=6, rnd=random.Random(5)):
    t0 = time.time()
    pa, pb, n = build(eps, rels_fn); e = tuple(range(n))
    G = closure([pa, pb], e); assert len(G) == n
    pb2 = mul(pb, pb); pbi = inv(pb)
    word = lambda seq: __import__('functools').reduce(mul, seq, e)
    pbe = pb if eps == 1 else pbi
    u = word([pb, pa, inv(pbe), pa]); v = word([pb2, pa, inv(mul(pbe, pbe)), pa])
    gensN = [u, v]
    Nset = closure(gensN, e)
    normal = all(mul(mul(inv(g), x), g) in Nset for g in (pa, pb) for x in gensN)
    idx = n // len(Nset)
    class2 = all(mul(comm(s, t), w) == mul(w, comm(s, t)) for s in gensN for t in gensN for w in gensN)
    comms = closure([comm(s, t) for s in gensN for t in gensN], e)
    Gl = list(G)
    invs = [x for x in Gl if x != e and mul(x, x) == e]; tris = [x for x in Gl if x != e and mul(x, mul(x, x)) == e]
    res = {}; cnt = 0; tries = 0
    pairs = ((x, y) for x in invs for y in tris) if mode == 'exhaustive' else iter(lambda: (rnd.choice(invs), rnd.choice(tris)), None)
    for x, y in pairs:
        tries += 1
        if mode != 'exhaustive' and (cnt >= k or tries > 20000): break
        if len(closure([x, y], e)) != n: continue
        cnt += 1; r = ham(Gl, mul, x, y); res[r] = res.get(r, 0) + 1
    print(f"{name:34s} |G|={n:5d} |N|={len(Nset):4d} idx={idx} normal={normal} N'<=Z(N)={class2} |N'|={len(comms):3d} "
          f"nonabelian={len(comms)>1} {mode} pairs={cnt} {res} {time.time()-t0:.0f}s", flush=True)
if __name__ == '__main__':
    z = lambda u, v: u**-1*v**-1*u*v
    def heis(q):
        return lambda u, v: [u**q, v**q, (u*v)**q, z(u,v)**-1*u**-1*z(u,v)*u, z(u,v)**-1*v**-1*z(u,v)*v]
    for q in (3, 4, 5, 6, 8):
        check(f'Heis-type q={q} eps=+1', 1, heis(q), 'exhaustive' if q <= 4 else 'random')
    for q in (3, 6):
        check(f'Heis-type q={q} eps=-1', -1, heis(q), 'random')
    # skew D: v^n = u^(n t) up to centre, d | t^2 - t + 1 (d = 3, t = 2; d = 7, t = 3)
    def skew(m, n, t, k):
        return lambda u, v: [u**m, v**n*u**(-n*t), z(u,v)**k, z(u,v)**-1*u**-1*z(u,v)*u, z(u,v)**-1*v**-1*z(u,v)*v]
    check('skew m=6 n=2 t=2 (d=3), k=2', 1, skew(6, 2, 2, 2))
    check('skew m=12 n=4 t=2 (d=3), k=4', 1, skew(12, 4, 2, 4))
    check('skew m=21 n=3 t=3 (d=7), k=3', 1, skew(21, 3, 3, 3))
    check('skew m=6 n=2 t=2 (d=3) eps=-1, k=2', -1, skew(6, 2, 2, 2))
