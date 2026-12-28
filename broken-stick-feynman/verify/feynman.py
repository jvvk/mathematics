"""Monte Carlo check of the simplex form (7) for K4:  p_3 = (8/pi) int_{Delta_5} prod_e beta_e^(1/2) / Phi(beta)^2.
Usage: feynman.py SAMPLES"""
import itertools, sys
import numpy as np

# K4 edges on vertices 0..3; Phi = sum over spanning trees T of prod_{e not in T} beta_e
E = list(itertools.combinations(range(4), 2))
def is_tree(es):
    parent = list(range(4))
    def find(x):
        while parent[x] != x: x = parent[x]
        return x
    for e in es:
        u, v = find(E[e][0]), find(E[e][1])
        if u == v: return False
        parent[u] = v
    return True
TREES = [t for t in itertools.combinations(range(6), 3) if is_tree(t)]
assert len(TREES) == 16
COTREES = [tuple(e for e in range(6) if e not in t) for t in TREES]

def Phi(b):  # b: (N, 6)
    return sum(np.prod(b[:, list(c)], axis=1) for c in COTREES)

def mc(N, seed):
    if N < 1:
        raise ValueError("the number of samples must be positive")
    rng = np.random.default_rng(seed)
    tot = []
    for size in [10**6] * (N // 10**6) + [N % 10**6] * (N % 10**6 > 0):
        b = rng.dirichlet(np.ones(6), size=size)
        # Dirichlet(1^6) has density 5! on the simplex; the simplex has volume 1/5!
        f = np.prod(np.sqrt(b), axis=1) / Phi(b) ** 2 / 120.0
        tot.append(f)
    f = np.concatenate(tot)
    return 8 * f.mean() / np.pi, 8 * f.std() / np.pi / np.sqrt(len(f))

if __name__ == "__main__":
    try:
        N = float(sys.argv[1])
        N = int(N) if N.is_integer() and len(sys.argv) == 2 else 0
    except (IndexError, ValueError, OverflowError):
        N = 0
    if N < 1000:
        raise SystemExit("usage: feynman.py SAMPLES (at least 1000)")
    p, se = mc(N, 1)
    ok = abs(p - 0.0125749944167) < 5 * se
    print(f"K4: {p:.9f} +- {se:.1e}, expected 0.0125749944167: {'agrees' if ok else 'DISAGREES'}")
    raise SystemExit(0 if ok else 1)
