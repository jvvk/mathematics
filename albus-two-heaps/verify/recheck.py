#!/usr/bin/env python3
"""Independent check of the two-heap ALBUS theorem. Standard library only; prints ALL CHECKS PASSED.

Rule: remove r >= 1 counters from one heap, r not equal to the size of any current heap. Normal play.
 1. Exact outcomes (P or N) for all heaps a, b <= N by dynamic programming straight from the rule (single heaps
    included), compared with the theorem's set P*.
 2. Lemma 2 for n <= M: the partners of n (the c with {c, n} in P*) are exactly the set given by cases (a)-(e),
    and that set is {u} or {u, u + n} with u <= n.
Refuses to run under python -O (the checks are assertions).
"""
import sys

if not __debug__:
    sys.exit("recheck.py relies on assert: run it without -O")

N = 1000
M = 100_000
COUNT = 1000  # unordered P-positions with both heaps <= N


def val(n: int, p: int) -> int:
    e = 0
    while n % p == 0:
        n //= p; e += 1
    return e


def in_S(k: int) -> bool:
    return (val(k, 2) + val(k, 3) + val(k, 5)) % 2 == 0


def in_T(k: int) -> bool:
    return val(k, 2) == 0 and val(k, 3) % 2 == 0 and val(k, 5) % 2 == 0


def in_P(a: int, b: int) -> bool:
    """The theorem: {k, k}, {k, 2k} for k in S; {2k, 3k}, {3k, 5k} for k in T."""
    a, b = min(a, b), max(a, b)
    if a == b or b == 2 * a:
        return in_S(a)
    if 2 * b == 3 * a or 3 * b == 5 * a:  # (2k, 3k) or (3k, 5k)
        k = a // 2 if 2 * b == 3 * a else a // 3
        return in_T(k)
    return False


def game_values(n: int) -> list[list[bool]]:
    """lose[a][b] for 0 <= a, b <= n: True iff the player to move loses. Heaps of size 0 are absent."""
    lose = [[False] * (n + 1) for _ in range(n + 1)]
    for a in range(n + 1):
        for b in range(n + 1):
            sizes = {h for h in (a, b) if h > 0}
            win = False
            for h_index, h in ((0, a), (1, b)):
                for r in range(1, h + 1):
                    if r in sizes:
                        continue
                    na, nb = (a - r, b) if h_index == 0 else (a, b - r)
                    if lose[na][nb]:
                        win = True; break
                if win:
                    break
            lose[a][b] = not win
    return lose


def check_game() -> None:
    lose = game_values(N)
    assert lose[1][0] and all(not lose[a][0] for a in range(2, N + 1)), "one heap: P exactly at size 1"
    bad = [(a, b) for a in range(1, N + 1) for b in range(1, N + 1) if lose[a][b] != in_P(a, b)]
    assert not bad, bad[:5]
    count = sum(lose[a][b] for a in range(1, N + 1) for b in range(a, N + 1))
    print(f"outcomes for heaps <= {N}: P-positions agree with the theorem ({count} unordered)")
    assert count == COUNT, count


def lemma2_partners(n: int) -> list[int]:
    """The partner set of Lemma 2, cases (a)-(e), from the exponents of 2, 3 and 5 alone."""
    al, be, ga = val(n, 2), val(n, 3), val(n, 5)
    if (al + be + ga) % 2 == 0:
        return [n, 2 * n]                                  # (a)
    if al >= 1 and not (al == 1 and be % 2 == 0 and ga % 2 == 0):
        return [n // 2]                                    # (b)
    if al == 1:
        return [n // 2, 3 * n // 2]                        # (c)
    if be % 2 == 1:
        return [2 * n // 3, 5 * n // 3]                    # (d)
    return [3 * n // 5]                                    # (e)


def check_partners() -> None:
    for n in range(1, M + 1):
        cand = {n, 2 * n, n // 2, 3 * n // 2, 2 * n // 3, 5 * n // 3, 3 * n // 5}
        part = sorted(c for c in cand if c >= 1 and in_P(c, n))
        assert part == lemma2_partners(n), (n, part, lemma2_partners(n))
        assert part[0] <= n, (n, part)
        assert len(part) == 1 or (len(part) == 2 and part[1] == part[0] + n), (n, part)
    print(f"Lemma 2: for n <= {M}, Part(n) is the set of cases (a)-(e), and it is {{u}} or {{u, u + n}} with u <= n")


if __name__ == "__main__":
    check_game(); check_partners()
    print("ALL CHECKS PASSED")
