"""Independent check of Proposition 16 (stationary cops on at most eight vertices).

For random symmetric distances on n = 3..8 points (small integers, so that ties are frequent), the program picks
the cops p, q exactly as the proof does, and then searches for an infinite walk that never stays, never reverses
immediately and has no step blocked by p or q. A cop at p blocks v -> u when u = p or d(p, u) <= d(v, u). Such a
walk exists exactly when the graph of states (previous vertex, current vertex) with admissible moves has a cycle.
The proof says it never does. As a control, the program also records how often one stationary cop alone leaves an
admissible infinite walk for n >= 6, which shows that the search can find one. Finally it checks that eight is
sharp for two stationary cops: on nine points in three triangles (distance 1 inside a triangle, 2 across), every
placement of two cops leaves a triangle the robber can circle.

Run: python3 -I walks_check.py   (prints OK and counts; exits 1 on failure)
"""

from __future__ import annotations

import itertools
import random
import sys

Dist = list[list[int]]


def edge_key(d: Dist, u: int, v: int) -> tuple[int, int, int]:
    a, b = min(u, v), max(u, v)
    return (d[u][v], a, b)  # length first, then a fixed order on pairs


def sel(d: Dist, S: list[int], u: int) -> int:
    return min((w for w in S if w != u), key=lambda w: edge_key(d, u, w))


def excl(d: Dist, S: list[int], p: int) -> set[int]:
    return {p} | {u for u in S if u != p and sel(d, S, u) == p}


def blocks(d: Dist, p: int, v: int, u: int) -> bool:
    return u == p or d[p][u] <= d[v][u]


def one_cop_choice(d: Dist, S: list[int]) -> int:
    """Lemma 15: some p in S leaves at most two vertices of S outside E_S(p)."""
    if len(S) <= 2:
        return S[0] if S else 0
    for p in S:
        if len(set(S) - excl(d, S, p)) <= 2:
            return p
    raise AssertionError(f"Lemma 15 fails on S={S}")


def proof_choice(d: Dist, n: int) -> tuple[int, int]:
    V = list(range(n))
    if n <= 5:
        p = one_cop_choice(d, V)
        return p, p
    selected = [sel(d, V, u) for u in V]
    double = len(set(selected)) < n
    if double:
        p = next(p for p in V if len(excl(d, V, p)) >= 3)
    elif n == 6:
        p = 0
    else:  # n == 8, four mutual pairs
        assert n == 8 and all(selected[selected[u]] == u for u in V), (
            "selection is not an involution"
        )
        x = 0
        y = selected[x]
        B = {x, y}
        p = min((w for w in V if w not in B), key=lambda w: (d[w][x], w))
        A = {p, selected[p]}
        q = min((w for w in V if w not in A | B), key=lambda w: (d[w][y], w))
        return p, q
    S = [u for u in V if u not in excl(d, V, p)]
    return p, one_cop_choice(d, S)


def infinite_walk_exists(d: Dist, n: int, cops: tuple[int, ...]) -> bool:
    def ok(v: int, u: int) -> bool:
        return u != v and not any(blocks(d, c, v, u) for c in cops)

    states = [(a, b) for a in range(n) for b in range(n) if a != b and ok(a, b)]
    succ = {
        s: [(s[1], u) for u in range(n) if u != s[0] and ok(s[1], u)] for s in states
    }
    # cycle detection by repeatedly removing states with no successor among the remaining states
    alive = set(states)
    changed = True
    while changed:
        changed = False
        for s in list(alive):
            if not any(t in alive for t in succ[s]):
                alive.discard(s)
                changed = True
    return bool(alive)


def random_dist(rng: random.Random, n: int, top: int) -> Dist:
    d = [[0] * n for _ in range(n)]
    for i, j in itertools.combinations(range(n), 2):
        d[i][j] = d[j][i] = rng.randint(1, top)
    return d


def main() -> None:
    rng = random.Random(20261230)
    trials = 0
    control_hits = 0
    control_trials = 0
    for n in range(3, 9):
        for top in (1, 2, 3, 5, 50):
            for _ in range(400):
                d = random_dist(rng, n, top)
                p, q = proof_choice(d, n)
                cops = (p,) if n <= 5 else (p, q)
                assert not infinite_walk_exists(d, n, cops), (
                    f"walk survives: n={n} d={d} cops={cops}"
                )
                trials += 1
                if n >= 6:
                    control_trials += 1
                    control_hits += infinite_walk_exists(d, n, (p,))
    # The four-pairs case of the proof (n = 8, selection an involution) is rare in random tables, so build it:
    # distance 1 inside four fixed pairs and random larger distances across pairs.
    four_pairs = 0
    for top in (2, 3, 5, 50):
        for _ in range(1500):
            perm = list(range(8))
            rng.shuffle(perm)
            partner = {}
            for k in range(0, 8, 2):
                partner[perm[k]], partner[perm[k + 1]] = perm[k + 1], perm[k]
            d = [[0] * 8 for _ in range(8)]
            for i, j in itertools.combinations(range(8), 2):
                d[i][j] = d[j][i] = 1 if partner[i] == j else rng.randint(2, top)
            assert all(sel(d, list(range(8)), u) == partner[u] for u in range(8))
            p, q = proof_choice(d, 8)
            assert not infinite_walk_exists(d, 8, (p, q)), f"walk survives (four pairs): d={d} cops={(p, q)}"
            four_pairs += 1
    assert control_hits > 0, "control never found a walk: the search may be broken"
    # Nine points: three triangles. No placement of two stationary cops excludes every admissible walk.
    tri = [[0 if i == j else (1 if i // 3 == j // 3 else 2) for j in range(9)] for i in range(9)]
    nine = 0
    for p, q in itertools.combinations_with_replacement(range(9), 2):
        assert infinite_walk_exists(tri, 9, (p, q)), f"nine points: cops {(p, q)} exclude every walk"
        nine += 1
    print(
        f"OK: {trials} random distance tables and {four_pairs} four-pairs tables, no admissible infinite walk; "
        f"control: one cop alone leaves a walk in {control_hits}/{control_trials} cases with n >= 6; "
        f"nine points: all {nine} placements of two cops leave a walk"
    )


if __name__ == "__main__":
    if not __debug__:
        sys.exit("run without -O: the checks are assert statements")
    try:
        main()
    except AssertionError as exc:
        print("FAIL:", exc)
        sys.exit(1)
