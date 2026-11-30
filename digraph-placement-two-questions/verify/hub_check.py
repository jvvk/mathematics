"""Q6.6 exploration. Game values compared via outcomes of G - H (exact, memoised).
(1) hub lemma: G with a Left winning first move; add blue u with u->all and all->u; check G' = G.
(2) smallest strongly connected digraph equal to 0."""
import itertools, random, sys
from functools import lru_cache
sys.setrecursionlimit(100000)

def closed(n, arcs):
    N = [1 << v for v in range(n)]
    for u, v in arcs: N[u] |= 1 << v
    return N

class Sum:
    """G - H: G as (N, blue), H negated (colours swapped). Left wins with Left to move?"""
    def __init__(self, G, H):
        (n1, N1, b1), (n2, N2, b2) = G, H
        self.N = N1 + [x << n1 for x in N2]; self.n = n1 + n2
        self.blue = b1 | (((1 << n2) - 1) & ~b2) << n1  # H's red become Left's
        self.full = (1 << self.n) - 1
        self.win = lru_cache(maxsize=None)(self._win)
    def _win(self, mask, left):
        mine = mask & (self.blue if left else ~self.blue)
        while mine:
            b = mine & -mine; mine ^= b
            if not self.win(mask & ~self.N[b.bit_length() - 1], not left): return True
        return False

def eq(G, H):
    s = Sum(G, H); return not s.win(s.full, True) and not s.win(s.full, False)

def leftwins_first(G):
    n, N, b = G; s = Sum(G, (0, [], 0)); return s.win(s.full, True)

def hub(G):
    n, N, b = G; N2 = [x | (1 << n) for x in N] + [(1 << (n + 1)) - 1]
    return (n + 1, N2, b | (1 << n))

random.seed(1); tested = 0
for _ in range(3000):
    n = random.randint(1, 7)
    arcs = [(u, v) for u in range(n) for v in range(n) if u != v and random.random() < random.random()]
    G = (n, closed(n, arcs), random.getrandbits(n))
    if leftwins_first(G):
        tested += 1
        assert eq(hub(G), G), (n, arcs, G[2])
print("hub lemma holds on", tested, "random positions with a Left winning first move")

def strongly_connected(n, N):
    for s in range(n):
        seen = 1 << s; frontier = [s]
        while frontier:
            v = frontier.pop(); out = N[v] & ~seen
            while out:
                b = out & -out; out ^= b; seen |= b; frontier.append(b.bit_length() - 1)
        if seen != (1 << n) - 1: return False
    return True

ZERO = (0, [], 0)
for n in range(1, 6):
    pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
    found = None
    for bits in itertools.product((0, 1), repeat=len(pairs)):
        arcs = [p for p, t in zip(pairs, bits) if t]; N = closed(n, arcs)
        if not strongly_connected(n, N): continue
        for blue in range(1 << n):
            if eq((n, N, blue), ZERO): found = (arcs, blue); break
        if found: break
    print("n =", n, "strongly connected 0:", found)
    if found: break
assert found and n == 4, "the smallest strongly connected zero should have exactly 4 vertices"
