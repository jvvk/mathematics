"""Prints the example values of the paper (compared with the text by recheck_table.py) and tests the regret properties
(R1)-(R3) on random weights, for the utilities 1[wins >= k]. Exits nonzero on failure."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import random, sys

def check(ok, *info):
    if not ok: sys.exit(f"FAILED {info}")

def solver(a, b):
    def play(w, i, r):
        p, q = (a, b) if r else (1 - a, 1 - b)
        return tuple((p if h == i else q) * x for h, x in enumerate(w))
    @lru_cache(None)
    def V(n, k, w):  # utility 1[wins >= k]
        if n == 0:
            return sum(w) if k <= 0 else F(0)
        return max(A(n, k, i, w) for i in range(len(w)))
    def A(n, k, i, w):
        return V(n - 1, k - 1, play(w, i, 1)) + V(n - 1, k, play(w, i, 0))
    return play, V, A

def law(a, b, w, n, rule):
    """Distribution of the number of wins for rule(history, weights)."""
    play, _, _ = solver(a, b)
    d = [F(0)] * (n + 1)
    def go(w, hist, s):
        if len(hist) == n:
            d[s] += sum(w); return
        i = rule(hist, w)
        go(play(w, i, 1), hist + ((i, 1),), s + 1); go(play(w, i, 0), hist + ((i, 0),), s)
    go(tuple(w), (), 0)
    return [sum(d[k:]) for k in range(n + 1)]

def example():
    a, b, w = F(2, 3), F(1, 3), (F(1, 3),) * 3
    my = lambda h, w: w.index(max(w))
    print("myopic     P(S>=k), n=4:", *law(a, b, w, 4, my))
    print("one arm    P(S>=k), n=4:", *law(a, b, w, 4, lambda h, w: 0))
    print("rotation   P(S>=k), n=4:", *law(a, b, w, 4, lambda h, w: len(h) % 3))
    _, V, A = solver(a, b)
    print("optimal    P(S>=k), n=4:", *[V(4, k, w) for k in range(5)])
    for w in [(4, 2, 1), (4, 2, 2), (4, 2, 0), (4, 2, 3), (4, 1, 1)]:
        w = tuple(map(F, w))
        print("regrets n=3 k=2 at", *w, ":", *[V(3, 2, w) - A(3, 2, j, w) for j in range(3)])

def properties(trials=4000, seed=1):
    rnd = random.Random(seed); cnt = [0, 0, 0]; strict = 0
    P = [F(0), F(1, 5), F(1, 3), F(1, 2), F(3, 4), F(1)]
    for _ in range(trials):
        a, b = rnd.sample(P, 2); m = rnd.randint(2, 4); n = rnd.randint(1, 5 if m < 4 else 4); k = rnd.randint(1, n)
        _, V, A = solver(a, b); sc = lambda x: (a - b) * x
        D = lambda j, w: V(n, k, w) - A(n, k, j, w)
        w = tuple(F(rnd.randint(0, 6)) for _ in range(m)); j = rnd.randrange(m)
        if all(sc(x) <= sc(w[j]) for x in w):
            check(D(j, w) == 0, a, b, n, k, w, j); cnt[0] += 1
        sg = 1 if a > b else -1  # raising a score = moving the weight by sg
        w2 = tuple(max(F(0), x + (-sg if h == j else sg) * rnd.randint(0, 3)) for h, x in enumerate(w))
        check(D(j, w) <= D(j, w2), a, b, n, k, w, j); cnt[1] += 1; strict += D(j, w) < D(j, w2)
        low = [F(x) for x in range(8) if sc(x) <= sc(w[j])]
        w3 = tuple(rnd.choice(low) if h != j and sc(x) <= sc(w[j]) else x for h, x in enumerate(w))
        check(D(j, w) == D(j, w3), a, b, n, k, w, j); cnt[2] += w3 != w
    print("properties hold: R1, R2, R3 cases", cnt, "strict R2:", strict)

if __name__ == "__main__":
    example(); properties()
