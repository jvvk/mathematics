"""Exact random test of the regret properties for general payoffs: one arm has law F1, the others F2, on {0,1,2}.
phi is any function (not nec. monotone) on 0..2n with sign * (E phi(u+X) - E phi(u+Y)) >= 0 for the reachable shifts
u = 0..2n-2, not all differences zero; score = sign * weight."""
from fractions import Fraction as F
from functools import lru_cache
import random, sys

def check(ok, *info):
    if not ok: sys.exit(f"FAILED {info}")

def law(r):
    c = [r.randint(0, 3) for _ in range(3)]
    return tuple(F(x, sum(c)) for x in c) if sum(c) else law(r)

def main(trials, seed=5):
    r = random.Random(seed); done = mono = strict = r1 = r3 = 0; neg = 0
    while done < trials:
        f1, f2 = law(r), law(r); n = r.randint(1, 3); m = r.randint(2, 4); L = 2 * n + 1
        phi = tuple(F(r.randint(0, 5)) for _ in range(L))
        d = [sum((f1[x] - f2[x]) * phi[u + x] for x in range(3)) for u in range(L - 2)]
        if all(x == 0 for x in d) or not (all(x >= 0 for x in d) or all(x <= 0 for x in d)): continue
        sg = 1 if all(x >= 0 for x in d) else -1
        T = lambda w, i, x: tuple((f1 if h == i else f2)[x] * y for h, y in enumerate(w))
        @lru_cache(None)
        def V(n, u, w): return phi[u] * sum(w) if n == 0 else max(A(n, u, i, w) for i in range(m))
        def A(n, u, i, w): return sum(V(n - 1, u + x, T(w, i, x)) for x in range(3))
        D = lambda j, w: V(n, 0, w) - A(n, 0, j, w)
        w = tuple(F(r.randint(0, 5)) for _ in range(m)); j = r.randrange(m); s = lambda x: sg * x
        if all(s(x) <= s(w[j]) for x in w): check(D(j, w) == 0, "R1", f1, f2, phi, w, j); r1 += 1
        w2 = tuple(max(F(0), x + (-sg if h == j else sg) * r.randint(0, 3)) for h, x in enumerate(w))
        check(D(j, w) <= D(j, w2), "R2", f1, f2, phi, w, w2, j); strict += D(j, w) < D(j, w2)
        low = [F(x) for x in range(7) if s(x) <= s(w[j])]
        w3 = tuple(r.choice(low) if h != j and s(x) <= s(w[j]) else x for h, x in enumerate(w))
        check(D(j, w) == D(j, w3), "R3", f1, f2, phi, w, w3, j); r3 += w3 != w
        done += 1; neg += sg < 0; mono += list(phi) == sorted(phi)
    print(f"{done} cases pass: R1 {r1}, strict R2 {strict}, R3 {r3}; reversed sign {neg}; nondecreasing phi {mono}")
main(3000)
