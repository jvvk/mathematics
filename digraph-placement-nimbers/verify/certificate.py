"""Certificate for f(*n) = 2n in Digraph placement (standard library only). Exits nonzero on any failure.

Outcomes of P + *k are computed exactly by memoised search over (set of remaining vertices, heap, player to move).
Checks: (1) the 2n-vertex ordinal-sum stack equals *n for n <= 6; (2) the Lemma (P <= *m and P not <= *j, j < m,
imply a Left run of length >= j + 1) on random positions; (3) random walks through realisations of *2, *3, *4 with up
to 2n + 3 vertices: each has >= n blue and >= n red vertices and a Left run >= n."""
import random
import sys
from functools import lru_cache


def need(ok: bool, what: str) -> None:
    if not ok:
        sys.exit(f"FAIL: {what}")


class Game:
    """Digraph placement position: vertices 0..n-1, arcs, blue = bitmask of Left's vertices."""

    def __init__(self, n: int, arcs, blue: int):
        self.n, self.blue, self.full = n, blue, (1 << n) - 1
        self.N = [1 << v for v in range(n)]  # closed out-neighbourhoods
        for u, v in arcs:
            self.N[u] |= 1 << v
        self.win = lru_cache(maxsize=None)(self._win)
        self.run = lru_cache(maxsize=None)(self._run)

    def moves(self, mask: int, left: bool):
        m = mask & (self.blue if left else self.full & ~self.blue)
        while m:
            b = m & -m
            m ^= b
            yield mask & ~self.N[b.bit_length() - 1]

    def _win(self, mask: int, heap: int, left: bool) -> bool:
        """True if the player to move wins mask + *heap."""
        return (any(not self.win(m2, heap, not left) for m2 in self.moves(mask, left))
                or any(not self.win(mask, h, not left) for h in range(heap)))

    def leq(self, mask: int, j: int) -> bool:  # P <= *j: Right wins P + *j with Left to move
        return not self.win(mask, j, True)

    def geq(self, mask: int, j: int) -> bool:  # P >= *j: Left wins P + *j with Right to move
        return not self.win(mask, j, False)

    def _run(self, mask: int) -> int:  # longest sequence of consecutive Left moves
        return max((1 + self.run(m2) for m2 in self.moves(mask, True)), default=0)


def stack(n: int):
    arcs, blue = [], 0
    for i in range(n):
        a, b = 2 * i, 2 * i + 1
        blue |= 1 << a
        arcs += [(a, b), (b, a)]
        for j in range(i + 1, n):
            arcs += [(x, y) for x in (a, b) for y in (2 * j, 2 * j + 1)]
    return 2 * n, set(arcs), blue


def mutate(n, arcs, blue, rng, maxn):
    arcs = set(arcs)
    r = rng.random()
    if r < 0.45:
        u, v = rng.randrange(n), rng.randrange(n)
        if u != v:
            arcs ^= {(u, v)}
    elif r < 0.6:
        blue ^= 1 << rng.randrange(n)
    elif r < 0.8 and n < maxn:
        w = n
        n += 1
        arcs |= {(u, w) for u in range(w) if rng.random() < 0.4} | {(w, u) for u in range(w) if rng.random() < 0.4}
        if rng.random() < 0.5:
            blue |= 1 << w
    elif n > 2:
        d = rng.randrange(n)
        n -= 1
        rel = lambda x: x if x < d else x - 1
        arcs = {(rel(u), rel(v)) for u, v in arcs if d not in (u, v)}
        blue = sum(1 << rel(x) for x in range(n + 1) if x != d and blue >> x & 1)
    return n, arcs, blue


def main() -> None:
    for n in range(1, 7):
        g = Game(*stack(n))
        need(g.leq(g.full, n) and g.geq(g.full, n), f"stack({n}) = *{n}")
        need(g.run(g.full) == n, f"stack({n}) Left run = {n}")
    rng = random.Random(2026)
    K, lemma = 7, 0
    for _ in range(3000):
        n = rng.randint(1, 9)
        g = Game(n, [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < rng.uniform(.1, .9)],
                 rng.getrandbits(n))
        for _ in range(4):
            mask = g.full & rng.getrandbits(n) if rng.random() < .6 else g.full
            D = [g.leq(mask, j) for j in range(K)]
            for j in range(K):
                for m in range(j + 1, K):
                    if D[m] and not D[j]:
                        lemma += 1
                        need(g.run(mask) >= j + 1, f"Lemma at n={n}, j={j}, m={m}")
    walks = {}
    for t, steps in ((2, 4000), (3, 6000), (4, 2500)):
        cur = stack(t)
        for _ in range(steps):
            cand = mutate(*cur, rng, 2 * t + 3)
            g = Game(*cand)
            if g.leq(g.full, t) and g.geq(g.full, t):
                cur = cand
                nb = bin(cand[2]).count("1")
                need(nb >= t and cand[0] - nb >= t and g.run(g.full) >= t, f"walk realisation of *{t}: {cand}")
                walks[t] = walks.get(t, 0) + 1
    print(f"stacks *1..*6 verified; Lemma on {lemma} instances; realisations visited {walks}; failures=0")


if __name__ == "__main__":
    main()
