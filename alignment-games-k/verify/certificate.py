"""Exact certificate for the alignment game with both players choosing k-sets (standard library only).

For each instance it finds levels 0 <= s <= t filling the two-level table of the theorem, builds the marginals
x (Searcher) and y (Hider), and checks in rational arithmetic that
  max over Hider k-sets against x  ==  min over Searcher k-sets against y,
which certifies that both are optimal (Lemmas 2 and 4 of the note). k > n/2 is checked by complementation.
Exits nonzero on any failure."""
import random
import sys
from fractions import Fraction as F
from itertools import accumulate

HALF = F(1, 2)


def need(ok: bool, what: str) -> None:
    if not ok:
        sys.exit(f"FAIL: {what}")


def solve(c: list[F], k: int) -> tuple[F, F, list[F], list[F]] | None:
    """Search the candidate breakpoints for levels s <= t satisfying (H) and (S); c sorted decreasingly."""
    n = len(c)
    hs = list(accumulate(F(1) / ci for ci in c))
    S = set(c) | {F(l - 2 * k) / hs[l - 1] for l in range(1, n + 1)} | {F(0)}
    T = set(c) | {F(l - 2 * k + 2 * j) / hs[l - 1] for l in range(1, n + 1) for j in range(k + 1)} | {F(0)}
    for s in sorted(S):
        if s < 0:
            continue
        for t in sorted(T):
            if t < s:
                continue
            L = [i for i in range(n) if c[i] > t]
            Et = [i for i in range(n) if c[i] == t]
            Es = [i for i in range(n) if c[i] == s]
            Q = [i for i in range(n) if c[i] < s]
            cap = F(0) if s == t else HALF - s / (2 * t)
            rh = k - sum(HALF - s / (2 * c[i]) for i in L)
            rs = k - sum(HALF - t / (2 * c[i]) for i in L) - len(Q)
            if not (0 <= rh <= len(Et) * cap and 0 <= rs <= len(Es)):
                continue
            y = [F(0)] * n
            x = [F(0)] * n
            for i in L:
                y[i], x[i] = HALF - s / (2 * c[i]), HALF - t / (2 * c[i])
            for i in Et:
                y[i] = rh / len(Et)
            for i in Q:
                x[i] = F(1)
            for i in Es:
                x[i] = rs / len(Es)
            return s, t, x, y
    return None


def guarantees(c: list[F], k: int, x: list[F], y: list[F]) -> tuple[F, F]:
    """(best Hider k-set payoff against x, best Searcher k-set cost against y), via Lemma 2."""
    n = len(c)
    a = sorted((c[i] * (1 - 2 * x[i]) for i in range(n)), reverse=True)
    b = sorted(c[i] * (1 - 2 * y[i]) for i in range(n))
    return (sum(ci * xi for ci, xi in zip(c, x)) + sum(a[:k]),
            sum(ci * yi for ci, yi in zip(c, y)) + sum(b[:k]))


def value(c: list[F], k: int) -> F:
    """Certified value for any 0 <= k <= n; k > n/2 by complementation (both players take complements)."""
    n = len(c)
    if 2 * k > n:
        return value(c, n - k)
    if k == 0:
        return F(0)
    sol = solve(c, k)
    need(sol is not None, f"no levels for c={c}, k={k}")
    s, t, x, y = sol
    need(0 <= s <= t, f"levels out of order for c={c}, k={k}")
    need(all(0 <= v <= 1 for v in x + y) and sum(x) == k and sum(y) == k, f"bad marginals c={c}, k={k}")
    up, lo = guarantees(c, k, x, y)
    need(up == lo, f"guarantees differ for c={c}, k={k}: {up} vs {lo}")
    need(up == sum(ci * xi for ci, xi in zip(c, x)) + k * t, f"V != c.x + kt for c={c}, k={k}")
    return up


def main() -> None:
    ex = [F(v) for v in (6, 6, 6, 6, 6, 1)]
    need(value(ex, 2) == F(71, 5), "Section 1 example value 71/5")
    need(solve(ex, 2)[:2] == (F(6, 5), F(18, 5)), "Section 1 example levels s=6/5, t=18/5")
    fig = [F(v) for v in (10, 6, 6, 6, 5, 5, 3, 1)]
    need(value(fig, 2) == 16 and solve(fig, 2)[:2] == (2, 4), "Figure 1: s=2, t=4, V=16")
    need(value([F(10)] * 3 + [F(1)], 1) == 11, "tie example (10,10,10,1), k=1: V=11")
    for n in range(2, 13):
        for k in range(1, n):
            need(value([F(1)] * n, k) == F(2 * k * (n - k), n), f"equal weights n={n}, k={k}")
    rng = random.Random(3)
    count = 0
    for _ in range(3000):
        n = rng.randint(2, 11)
        mode = rng.random()
        if mode < 0.4:
            c = [F(rng.randint(1, 40), rng.randint(1, 40)) for _ in range(n)]
        elif mode < 0.7:
            c = [F(rng.randint(1, 4)) for _ in range(n)]
        else:
            c = [F(1, rng.randint(1, 60)) ** rng.randint(1, 3) for _ in range(n)]
        c.sort(reverse=True)
        for k in range(1, n):
            value(c, k)
            count += 1
    print(f"{count} exact certificates (3000 random weight vectors, ties included, n <= 11, every 1 <= k < n); "
          "examples, tie example and equal weights; failures=0")


if __name__ == "__main__":
    main()
