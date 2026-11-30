"""Exact certificate for the booby trap game on stars (standard library only). Exits nonzero on any failure.

For each star (arc lengths a_1 >= ... >= a_n, sum 1, a_1 < 1/2) it computes W* = max_S W(S) exactly, builds the
defender of Theorem 1 (mass (1 - W/a_j)^+ on arc j with density W/(a_j - y)^2 on [0, a_j - W], the rest at the
centre), and checks in rational arithmetic:
  * the defender is a probability distribution (F2) and a_1 <= 2W (F1);
  * Lemma 3 at its minimiser b_j = min(a_j, c), for every nonempty set E of arcs (E = all arcs included), and on a
    rational grid of b;
  * the attacker payoff against the defender, from the density itself, for every interval inside an arc and every
    connected set containing the centre on a rational mesh, is at most W*;
  * the opening example (arcs 1/4, 1/4, 1/5, 1/5, 1/10: W* = 1/5, centre mass 3/5)."""
import random
import sys
from fractions import Fraction as F
from itertools import combinations, product


def need(ok: bool, what: str) -> None:
    if not ok:
        sys.exit(f"FAIL: {what}")


def guarantee(pieces: list[F]) -> F:
    """Partition attacker: box i with probability proportional to 1/length; payoff (k - 1)/sum(1/length)."""
    return F(len(pieces) - 1) / sum(1 / p for p in pieces)


def wstar(a: list[F]) -> F:
    n = len(a)
    best = F(0)
    for r in range(1, n):
        for S in combinations(range(n), r):
            best = max(best, guarantee([a[j] for j in range(n) if j not in S] + [sum(a[j] for j in S)]))
    return best


def mass(aj: F, W: F, y: F) -> F:
    """Defender mass on [0, y] of an arc of length aj."""
    if aj <= W:
        return F(0)
    y = min(y, aj - W)
    return W / (aj - y) - W / aj


def kkt_point(aE: list[F]) -> tuple[list[F], F]:
    """b_j = min(a_j, c) with c = 1 - sum b (c is piecewise linear in itself; try each number of cut arcs)."""
    srt = sorted(aE)
    r = len(aE)
    for k in range(r + 1):  # the k largest arcs are cut to c
        unc = srt[: r - k]
        c = (F(1) - sum(unc, F(0))) / (k + 1)
        if c > 0 and all(x <= c for x in unc) and all(x >= c for x in srt[r - k:]):
            return [min(x, c) for x in aE], c
    raise AssertionError("no KKT point")


def check_star(a: list[F], mesh: int) -> F:
    n = len(a)
    W = wstar(a)
    need(a[0] <= 2 * W, f"F1 for {a}")
    m = [mass(x, W, x) for x in a]
    centre = 1 - sum(m)
    need(centre >= 0, f"F2 (defender mass) for {a}")
    for r in range(1, n + 1):
        for E in combinations(range(n), r):
            aE = [a[j] for j in E]
            b, c = kkt_point(aE)
            need(c > 0 and guarantee(b + [c]) <= W, f"Lemma 3 at the minimiser, a={a}, E={E}")
            grids = [[x * i / 4 for i in range(1, 5)] for x in aE]
            for bb in product(*grids):
                if sum(bb) < 1:
                    need(guarantee(list(bb) + [1 - sum(bb)]) <= W, f"Lemma 3 on the grid, a={a}, E={E}")
    pts = [[x * i / mesh for i in range(mesh + 1)] for x in a]
    for j in range(n):  # intervals [u, v] inside arc j, not containing the centre
        for i, u in enumerate(pts[j]):
            for v in pts[j][i:]:
                need((v - u) * (1 - (mass(a[j], W, v) - mass(a[j], W, u))) <= W, f"arc interval, a={a}")
    for depths in product(*pts):  # connected sets containing the centre
        uncovered = sum(m[j] - mass(a[j], W, depths[j]) for j in range(n))
        need(sum(depths) * uncovered <= W, f"centre set, a={a}, depths={depths}")
    return W


def main() -> None:
    ex = [F(1, 4), F(1, 4), F(1, 5), F(1, 5), F(1, 10)]
    need(check_star(ex, 4) == F(1, 5), "opening example W* = 1/5")
    need(1 - sum(mass(x, F(1, 5), x) for x in ex) == F(3, 5), "opening example centre mass 3/5")
    rng = random.Random(11)
    count = 0
    for _ in range(300):
        n = rng.randint(3, 5)
        while True:
            p = sorted((rng.randint(1, 40) for _ in range(n)), reverse=True)
            if 2 * p[0] < sum(p):
                break
        check_star([F(v, sum(p)) for v in p], 6 if n <= 4 else 4)
        count += 1
    for n in range(3, 9):
        check_star([F(1, n)] * n, 4)
        count += 1
    print(f"{count + 1} stars (random rational with n = 3..5, symmetric n = 3..8, the opening example): W*, defender, "
          "Lemma 3, every arc interval and centre set on the mesh; failures=0")


if __name__ == "__main__":
    main()
