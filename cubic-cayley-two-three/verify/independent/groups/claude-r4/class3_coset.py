"""Class-3 odd cases of cubic round 4 via Todd-Coxeter on the cosets of <b> (index |G|/3), giving X = Cos(G,<b>,a)
directly for the defining pair. Presentation: a^2, b^3, u^q, v^q, (uv)^q, all weight-4 left-normed commutators in u, v.
For q = 5 this is (free 2-generator class-3 exponent-5 group, order 5^5) extended by the order-6 quotient, so the index
must be 2*5^5 = 6250. Hamiltonicity of X by own Posa search (a5_posa.posa), cycle walk-checked."""
import sys, os, random, time
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'claude-r2'))
from a5_posa import posa
from sympy.combinatorics.free_groups import free_group
from sympy.combinatorics.fp_groups import FpGroup
F, A, B = free_group("a b")
c = lambda x, y: x**-1*y**-1*x*y
def run(name, eps, q, expect):
    t0 = time.time()
    u = B*A*B**(-eps)*A; v = B**2*A*B**(-2*eps)*A; z = c(u, v)
    rels = [A**2, B**3, u**q, v**q, (u*v)**q] + [c(c(z, x), y) for x in (u, v) for y in (u, v)]
    G = FpGroup(F, rels)
    ct = G.coset_enumeration([B], max_cosets=4_000_000); ct.compress(); ct.standardize()
    n = len(ct.table); ia = ct.A.index(A); ib = ct.A.index(B)
    pa = [ct.table[i][ia] for i in range(n)]; pb = [ct.table[i][ib] for i in range(n)]
    # X = orbital graph of the right action on cosets of H = <b>: base edges {0, 0.a.b^j}; N(0.g) = {0.a.b^j.g}.
    word = {0: []}; order = [0]
    for x in order:
        for L, P in (('a', pa), ('b', pb)):
            y = P[x]
            if y not in word: word[y] = word[x] + [L]; order.append(y)
    assert len(word) == n
    def apply(x, w):
        for L in w: x = (pa if L == 'a' else pb)[x]
        return x
    base = [pa[0], pb[pa[0]], pb[pb[pa[0]]]]
    und = [sorted({apply(y, word[x]) for y in base}) for x in range(n)]
    assert all(x in und[y] for x in range(n) for y in und[x]), 'orbital graph not symmetric'
    deg = sorted({len(s) for s in und})
    res = 'UNKNOWN'
    for seed in range(10):
        p = posa(und, random.Random(seed), 20_000_000)
        if p:
            assert len(set(p)) == n and all(p[(i+1) % n] in und[p[i]] for i in range(n)); res = f'HAM (seed {seed})'; break
    print(f"{name:30s} index of <b> = {n} (expected {expect}: {n == expect}) |G| = {3*n} degrees {deg} X: {res} {time.time()-t0:.0f}s", flush=True)
if __name__ == '__main__':
    run('q=5 class-3 exp-5, eps=+1', 1, 5, 2*5**5)
    run('q=5 class-3 exp-5, eps=-1', -1, 5, 2*5**5)
