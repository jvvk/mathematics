"""Exact check of Proposition 10 of box-search.tex (m = 10 and m = 12) from the definitions.

For each case: a list of (weight, rank vector) pairs. Build every order with its probability as a triple
(word, probability within the word, order), compute g(H) for every pair H of boxes, and compare with e3/e2.
Shares no code with the other scripts. Exits nonzero (also under python -O) if any check fails.
"""
from fractions import Fraction as F
from itertools import combinations
import sys

CASES = {
    10: [(F(2, 3), [1, 2, 4, 7, 8, 3, 9, 6, 5, 10]), (F(1, 3), [1, 2, 4, 7, 3, 10, 6, 8, 5, 9])],
    12: [(F(1), [1, 8, 11, 4, 2, 5, 3, 10, 6, 12, 9, 7])],
}
EXPECTED_ORDERS = {10: 440, 12: 312}
RATIOS = [(F(1), F(1)), (F(1000), F(1)), (F(1), F(997)), (F(3), F(7)), (F(22), F(5))]


def fail(msg: str) -> None:
    sys.exit(f"FAIL: {msg}")


def word_weights(m: int, a: F, b: F) -> dict[str, F]:
    """Lemma 5."""
    D = (m - 1) * (a*a + b*b) + 2*m*a*b
    E = (m*m - 1) * (a*a + b*b) + 2*(m*m - m + 1)*a*b
    lam = ((m + 1)*(a*a + b*b) + 2*(m - 2)*a*b) / ((m + 1) * D)
    mu = ((m - 2)*(m + 1)*a*a + 6*(m*m - m + 1)*a*b + (5*m - 4)*(m + 1)*b*b) / (6 * E)
    return {"A": lam*(1 - mu), "B": lam*mu, "C": (1 - lam)*(1 - mu), "D": (1 - lam)*mu}


def order(word: str, rkP: list[int], rkQ: list[int]) -> list[tuple[str, int]]:
    """P-box i is ('P', i); the P-box of rank r is opened at the r-th P of the word, likewise for Q."""
    m = len(rkP)
    byP = {rkP[i]: ("P", i) for i in range(m)}
    byQ = {rkQ[j]: ("Q", j) for j in range(m)}
    cp = cq = 0
    out = []
    for ch in word:
        if ch == "P":
            cp += 1; out.append(byP[cp])
        else:
            cq += 1; out.append(byQ[cq])
    return out


def strategy(m: int):
    """A, B: one rotation shared by both classes; C, D: independent rotations. The vector is shared."""
    words = {"A": "P"*m + "Q"*m, "B": "Q"*m + "P"*m, "C": "PQ"*m, "D": "QP"*m}
    for p, r in CASES[m]:
        rot = [[r[(x + t) % m] for x in range(m)] for t in range(m)]
        for w in "ABCD":
            if w in "AB":
                for t in range(m):
                    yield w, p / m, order(words[w], rot[t], rot[t])
            else:
                for t in range(m):
                    for u in range(m):
                        yield w, p / (m*m), order(words[w], rot[t], rot[u])


def check(m: int, a: F, b: F) -> tuple[int, int]:
    t = {("P", i): a for i in range(m)} | {("Q", j): b for j in range(m)}
    times = list(t.values())
    e2 = sum(x*y for x, y in combinations(times, 2))
    e3 = sum(x*y*z for x, y, z in combinations(times, 3))
    V = e3 / e2
    W = word_weights(m, a, b)
    if not all(W[w] > 0 for w in W):
        fail(f"m={m}: a word weight is not positive")
    orders = list(strategy(m))
    if sum(W[w]*p for w, p, _ in orders) != 1:
        fail(f"m={m}: weights do not sum to 1")
    for H in combinations(list(t), 2):
        g = F(0)
        for w, p, o in orders:
            last = max(o.index(H[0]), o.index(H[1]))
            g += W[w] * p * sum(t[x] for x in o[last + 1:])
        if g != V:
            fail(f"m={m} a/b={a/b}: g{H} = {g} != e3/e2 = {V}")
    return len(orders), len({tuple(o) for _, _, o in orders})


for m in CASES:
    for a, b in RATIOS:
        n, d = check(m, a, b)
        if (n, d) != (EXPECTED_ORDERS[m], EXPECTED_ORDERS[m]):
            fail(f"m={m}: {n} orders, {d} distinct")
        print(f"m={m} a/b={a/b}: {n} orders ({d} distinct), g(H) = e3/e2 for all {m*(2*m-1)} pairs", flush=True)
print("ALL OK")
