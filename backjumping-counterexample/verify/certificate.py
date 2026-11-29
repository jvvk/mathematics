"""Exact certificate for "Searching the easy place last" (Claude).

Recomputes, in exact rational arithmetic, every claim of Lemma 1, Theorem 2, Table 1, the appendix table and the
Section 5 remark. Standard library only; exits nonzero on failure; refuses to run under python3 -O.
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from itertools import combinations, permutations

if not __debug__:
    sys.exit("run without -O: the checks are assert statements")

T = F(101, 100)
A = {0: F(1), 1: F(3, 5), 2: F(6, 25)}
B = {0: F(1), 1: F(3, 8), 2: F(3, 32)}
LOCS = (0, 1, 2, 3, 4)
BLOCK = {1, 2, 3, 4}


def pr(S: frozenset[int]) -> F:
    """Pr(S) from the formula of Section 3."""
    a, b = len(S & {1, 2}), len(S & {3, 4})
    return (F(9, 10) if 0 in S else F(1)) * (T if a + b else F(1)) * A[a] * B[b]


def subsets(xs, nonempty: bool = True) -> list[frozenset[int]]:
    xs = list(xs)
    return [frozenset(c) for r in range(1 if nonempty else 0, len(xs) + 1) for c in combinations(xs, r)]


def atom(Tset: frozenset[int]) -> F:
    """Probability that exactly the locations in Tset succeed, from the construction in the proof of Lemma 1."""
    p0 = F(9, 10) if 0 in Tset else F(1, 10)
    pa = {(0, 0): F(1, 25), (1, 0): F(9, 25), (0, 1): F(9, 25), (1, 1): F(6, 25)}[(1 in Tset, 2 in Tset)]
    pb = {(0, 0): F(11, 32), (1, 0): F(9, 32), (0, 1): F(9, 32), (1, 1): F(3, 32)}[(3 in Tset, 4 in Tset)]
    block = T * pa * pb if Tset & BLOCK else 1 - 789 * T / 800
    return p0 * block


def cond(S: frozenset[int], C: frozenset[int]) -> F:
    return pr(S | C) / pr(C)


def coindep(Aset: frozenset[int], Bset: frozenset[int]) -> bool:
    for Ap in subsets(Aset):
        for Bp in subsets(Bset):
            for a in Aset:
                for b in Bset:
                    fa, fb, fab = frozenset({a}), frozenset({b}), frozenset({a, b})
                    if not (cond(Ap, Bp) == cond(Ap, fb) and cond(Bp, Ap) == cond(Bp, fa)
                            and cond(Ap, fab) == cond(Ap, fa) and cond(Bp, fab) == cond(Bp, fb)):
                        return False
    return True


def splits(Y: frozenset[int]) -> list[frozenset[int]]:
    """Co-independent splits A | Y-A of Y (A containing min Y)."""
    out = []
    for Aset in subsets(Y):
        rest = Y - Aset
        if rest and min(Y) in Aset and coindep(Aset, rest):
            out.append(Aset)
    return out


NODES = [({0}, BLOCK), ({1, 2}, {3, 4}), ({1}, {2}), ({3}, {4})]


def backjumping(order: tuple[int, ...], nodes=NODES) -> bool:
    for left, right in nodes:
        seq = [x for x in order if x in left | right]
        if (seq[0] in left) == (seq[1] in left):
            return False
    return True


def payoff(order: tuple[int, ...], h: int, prob=pr) -> F:
    return prob(frozenset(order[: order.index(h) + 1]))


def main() -> None:
    # Lemma 1: a genuine distribution whose success probabilities are Pr
    outcomes = subsets(LOCS, nonempty=False)
    assert all(atom(o) >= 0 for o in outcomes) and sum(atom(o) for o in outcomes) == 1
    assert min(atom(o) for o in outcomes) == F(303, 800000)
    for S in outcomes:
        assert sum(atom(o) for o in outcomes if S <= o) == pr(S), S
    assert T * F(789, 800) <= 1
    # Section 3: the quoted conditional probabilities
    assert cond(frozenset({2}), frozenset({1})) == F(2, 5) and pr(frozenset({2})) == F(303, 500)
    assert cond(frozenset({4}), frozenset({3})) == F(1, 4) and pr(frozenset({4})) == F(303, 800)
    # Lemma 1: complete reducibility, the forced tree, the factors
    for Y in subsets(LOCS):
        if len(Y) >= 2:
            assert splits(Y), Y
    assert splits(frozenset(LOCS)) == [frozenset({0})]
    assert splits(frozenset(BLOCK)) == [frozenset({1, 2})]
    for b in (3, 4):
        assert cond(frozenset({1}), frozenset({b})) / cond(frozenset({1}), frozenset({2})) == F(3, 2)
    for a in (1, 2):
        assert cond(frozenset({3}), frozenset({a})) / cond(frozenset({3}), frozenset({4})) == F(3, 2)
    for x in (1, 2):
        for y in (3, 4):
            assert cond(frozenset({x}), frozenset({0})) / cond(frozenset({x}), frozenset({y})) == T
    for i in LOCS:
        for j in LOCS:
            if i < j:
                r = pr(frozenset({i})) * pr(frozenset({j})) / pr(frozenset({i, j}))
                want = 1 if i == 0 else (3 * T / 2 if {i, j} in ({1, 2}, {3, 4}) else T)
                assert r == want, (i, j)
    # Theorem 2: the Hider strategy x*
    xs = [F(k, 383) for k in (5, 54, 54, 135, 135)]
    V = F(57946023, 306400000)
    orders = list(permutations(LOCS))
    X = {o: sum(xs[h] * payoff(o, h) for h in LOCS) for o in orders}
    assert max(X.values()) == V
    # worked example
    assert X[(1, 3, 0, 4, 2)] == (54 * F(303, 500) + 135 * F(909, 4000) + 5 * F(8181, 40000)
                                  + 135 * F(8181, 160000) + 54 * F(8181, 400000)) / 383 == V
    # Table 1: the Searcher strategy and its payoffs
    q = {(1, 3, 0, 4, 2): 314581077, (2, 4, 0, 3, 1): 131904031, (2, 4, 3, 0, 1): 183622172,
         (3, 2, 0, 4, 1): 597741207, (4, 1, 0, 3, 2): 600417333}
    assert sum(q.values()) == 1828265820
    table = {(1, 3, 0, 4, 2): ("8181/40000", "303/500", "8181/400000", "909/4000", "8181/160000"),
             (2, 4, 0, 3, 1): ("8181/40000", "8181/400000", "303/500", "8181/160000", "909/4000"),
             (2, 4, 3, 0, 1): ("8181/160000", "8181/400000", "303/500", "909/16000", "909/4000"),
             (3, 2, 0, 4, 1): ("8181/40000", "8181/400000", "909/4000", "303/800", "8181/160000"),
             (4, 1, 0, 3, 2): ("8181/40000", "909/4000", "8181/400000", "8181/160000", "303/800")}
    for o, row in table.items():
        assert all(payoff(o, h) == F(row[h]) for h in LOCS), o
    for h in LOCS:
        assert sum(F(w, 1828265820) * payoff(o, h) for o, w in q.items()) == V, h
    # best responses: 0 third or fourth; backjumping orders: 0 first or second
    best = [o for o in orders if X[o] == V]
    assert len(best) == 16 and all(o.index(0) in (2, 3) for o in best)
    bj = [o for o in orders if backjumping(o)]
    assert len(bj) == 32 and all(o.index(0) < 2 for o in bj)
    assert max(X[o] for o in orders if o.index(0) < 2) == F(57509703, 306400000)
    assert max(X[o] for o in bj) == F(57509703, 306400000)
    assert abs(float((V - F(57509703, 306400000)) / V) - 0.0075) < 5e-5
    # Section 5: the best orders cross between the pairs first (backjump below the root)
    assert all(backjumping(o, NODES[1:]) for o in best)
    # Appendix: thirty patterns, payoff times 306400000
    appendix = {"bab0a": 57946023, "ba0ba": 57946023, "abb0a": 57946023, "ab0ba": 57946023,
                "baba0": 57921480, "abba0": 57921480, "b0aba": 57509703, "ba0ab": 57283362,
                "ab0ab": 57283362, "baab0": 57185190, "baa0b": 57185190, "abab0": 57185190,
                "aba0b": 57185190, "a0bba": 56855223, "b0aab": 56847042, "a0bab": 56192562,
                "0baba": 55655703, "0abba": 55655703, "0abab": 54993042, "0baab": 54993042,
                "bba0a": 54673623, "bbaa0": 54649080, "bb0aa": 54564543, "b0baa": 54564543,
                "0bbaa": 52710543, "aabb0": 49004190, "aab0b": 49004190, "a0abb": 48829662,
                "aa0bb": 48567870, "0aabb": 47630142}
    marked_bj = {"b0aba", "a0bba", "b0aab", "a0bab", "0baba", "0abba", "0abab", "0baab"}
    seen = set()
    for o in orders:
        pat = "".join("0" if h == 0 else ("a" if h in (1, 2) else "b") for h in o)
        seen.add(pat)
        assert X[o] * 306400000 == appendix[pat], pat
        assert backjumping(o) == (pat in marked_bj), pat
    assert seen == set(appendix)
    # Section 5 remark: a sure-success location 5 as a new root above the example
    def pr5(S: frozenset[int]) -> F:
        return pr(S - {5})
    nodes5 = [({5}, {0, 1, 2, 3, 4})] + NODES
    orders5 = list(permutations((0, 1, 2, 3, 4, 5)))
    xs5 = xs + [F(0)]
    X5 = {o: sum(xs5[h] * payoff(o, h, pr5) for h in range(6)) for o in orders5}
    assert max(X5.values()) == V
    for h in range(6):
        col = sum(F(w, 1828265820) * payoff((5,) + o, h, pr5) for o, w in q.items())
        assert col == V if h < 5 else col == 1
    below = [o for o in orders5 if backjumping(o, nodes5[1:])]
    assert below and max(X5[o] for o in below) == F(57509703, 306400000)
    # factors of the extended tree stay at least one: the old root edge becomes Pr(x | 5) / Pr(x | y) = 1
    for y in (1, 2, 3, 4):
        assert pr5(frozenset({0, 5})) / pr5(frozenset({5})) / (pr5(frozenset({0, y})) / pr5(frozenset({y}))) == 1
    print("certificate: all checks passed")


if __name__ == "__main__":
    main()
