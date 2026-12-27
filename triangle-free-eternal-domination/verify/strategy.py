"""Plays the strategy of the paper on the graph built from a Hadamard matrix, against seven kinds of attacker.

usage: python3 -I strategy.py T MOVES SEED      (T = 28, or a power of 2 that is at least 32)

Ordinary play rarely reaches the clean positions, so the seventh kind restarts from a random position that forces one.
After every move the three conditions of the paper are checked from their definitions, and so is the move itself.
The graph is checked first: orthogonality, no triangle, order 4T-1, and a cover by 2T cliques."""
import random
import sys


def hadamard(t):
    if t == 28:  # Paley, q = 27: field elements a + bx + cx^2 with x^3 = x + 2 over the integers mod 3
        F = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)]

        def mul(p, q):
            r = [0] * 5
            for i in range(3):
                for j in range(3):
                    r[i + j] += p[i] * q[j]
            for k in (4, 3):
                r[k - 2] += r[k]
                r[k - 3] += 2 * r[k]
            return tuple(x % 3 for x in r[:3])

        squares = {mul(p, p) for p in F if any(p)}
        chi = lambda p: 0 if not any(p) else 1 if p in squares else -1
        sub = lambda p, q: tuple((x - y) % 3 for x, y in zip(p, q))
        H = [[1] * 28] + [[-1] + [chi(sub(p, q)) + (p == q) for q in F] for p in F]
    else:
        H = [[(-1) ** bin(r & i).count('1') for i in range(t)] for r in range(t)]
    assert len(H) == t and all(x in (1, -1) for r in H for x in r)
    assert all(sum(r[i] * r[j] for r in H) == 0 for i in range(t) for j in range(i)), 'not orthogonal'
    return H


def matching(words, ends):
    """A matching of the words into the ends along edges of the graph, or None."""
    partner = {}

    def go(w, seen):
        for i in range(T):
            y = (i, W[w][i])
            if y in ends and y not in seen:
                seen.add(y)
                if y not in partner or go(partner[y], seen):
                    partner[y] = w
                    return True
        return False

    if not all(go(w, set()) for w in sorted(words)):
        return None
    return {w: y for y, w in partner.items()}


def doubles(Y):
    return [i for i in range(T) if (i, 0) in Y and (i, 1) in Y]


def count(A, i, c):
    return sum(W[w][i] == c for w in A)


def check(M, Y):
    G = ALL - M
    p = matching(M, Y)
    assert len(M) == len(Y) and p is not None, 'condition (A)'
    assert all((i, c) in Y or count(G, i, c) >= 1 for i in range(T) for c in (0, 1)), 'condition (B)'
    d = len(doubles(Y))
    assert d <= CAP + 1, 'condition (C)'
    if d == CAP + 1:
        for i in range(T):
            occupied = ((i, 0) in Y) + ((i, 1) in Y)
            if occupied < 2:
                assert all(count(M, i, c) >= 2 and count(G, i, c) >= 2 - occupied for c in (0, 1)), 'condition (C), clean'
    return p


def attack(M, Y, n, mode, i0, b0):
    G = ALL - M
    free = [(i, c) for i in range(T) for c in (0, 1) if (i, c) not in Y]
    single = [y for y in free if (y[0], 1 - y[1]) in Y]
    empty = [y for y in free if y not in single]
    words = sorted(M)
    pick = lambda *lists: next((R.choice(l) for l in lists if l), None)
    if mode == 1:
        v = pick(single)
    elif mode == 2:
        v = pick(words)
    elif mode == 3:  # guard every word with digit b0 at edge i0, then attack that end
        v = pick([w for w in words if W[w][i0] == b0], [(i0, b0)] if (i0, b0) in free else [], single)
    elif mode == 4:
        v = pick(words) if n % 2 and len(words) > T - 12 else pick(single)
    elif mode == 5:
        v = pick(empty, single)
    elif mode == 6:  # the end at which the slide is not legal, then mixed attacks that keep the cap reached
        v = (i0, b0) if n % 60 == 0 else pick(single, empty) if n % 60 < 20 or n % 3 else pick(empty, words)
    else:
        v = None
    return v if v is not None else R.choice(free + words)


def answer(M, Y, p, v):
    """The new position and the name of the case. Every move is along an edge."""
    d, G = len(doubles(Y)), ALL - M
    if isinstance(v, int):
        if d <= CAP:
            y = p[v]
        else:
            lonely = [y for y in Y if count(M - {v}, *y) == 0]
            if lonely:
                y = p[v]
                assert y in lonely and y[0] in doubles(Y)
            else:
                j = R.choice(doubles(Y))
                y = (j, W[v][j])
        assert y in Y and y[1] == W[v][y[0]]
        return M - {v}, Y - {y}, 'word, clean' if d > CAP else 'word'
    i, b = v
    is_single = (i, 1 - b) in Y
    legal = count(M, i, b) >= 1 and count(G, i, 1 - b) >= 1
    if is_single and d >= CAP and legal:
        return M, (Y - {(i, 1 - b)}) | {v}, 'slide' + ', clean' * (d > CAP)
    assert not (is_single and d > CAP), 'a clean position must allow the slide'
    Y2 = Y | {v}
    need_clean = len(doubles(Y2)) == CAP + 1

    def fine(u):
        G2 = G - {u}
        for j in range(T):
            occupied = ((j, 0) in Y2) + ((j, 1) in Y2)
            for c in (0, 1):
                k = count(G2, j, c)
                if (j, c) not in Y2 and k < 1 or need_clean and occupied < 2 and k < 2 - occupied:
                    return False
        return True

    good = [u for u in sorted(G) if W[u][i] == b and fine(u)]
    assert good, 'no word can be brought'
    return M | {R.choice(good)}, Y2, ('bring, single' + ', clean' * need_clean) if is_single else 'bring, empty' + ', clean' * need_clean


def forcing(i0, b0):
    """CAP double edges, the edge i0 single with its end 1 - b0 guarded, and digit 1 - b0 at i0 in all words of M."""
    pool = [w for w in sorted(ALL) if W[w][i0] == 1 - b0]
    e = R.randrange(CAP + T - len(pool), CAP + 5)
    others = [i for i in range(T) if i != i0]
    R.shuffle(others)
    Y = {(i, c) for i in others[:CAP] for c in (0, 1)} | {(i, R.randrange(2)) for i in others[CAP + e:]} | {(i0, 1 - b0)}
    return set(R.sample(pool, len(Y))), Y


def check_graph():
    edges = {frozenset([(i, 0), (i, 1)]) for i in range(T)} | {frozenset([w, (i, W[w][i])]) for w in ALL for i in range(T)}
    nb = {v: set() for e in edges for v in e}
    for a, b in map(tuple, edges):
        nb[a].add(b)
        nb[b].add(a)
    assert len(nb) == 4 * T - 1 and not any(nb[a] & nb[b] for a, b in map(tuple, edges)), 'order or triangle'
    p = matching(ALL, {(i, c) for i in range(T) for c in (0, 1)})
    assert p is not None and len(set(p.values())) == 2 * T - 1, 'clique cover'


T, MOVES, SEED = map(int, sys.argv[1:])
R = random.Random(SEED)
CAP = T // 2 - 6
ALL = set(range(2 * T - 1))
try:
    H = hadamard(T)
    W = [[int(x * s == 1) for x in r] for s in (1, -1) for r in H]
    W.pop(R.randrange(2 * T))
    check_graph()
    M, Y, seen = set(), set(), {}
    p = check(M, Y)
    for n in range(MOVES):
        if n % 60 == 0:
            mode, i0, b0 = R.randrange(7), R.randrange(T), R.randrange(2)
            if mode == 6:
                M, Y = forcing(i0, b0)
                p = check(M, Y)
        M, Y, name = answer(M, Y, p, attack(M, Y, n, mode, i0, b0))
        seen[name] = seen.get(name, 0) + 1
        p = check(M, Y)
except AssertionError as e:
    print('FAILED: strategy.py:', e)
    sys.exit(1)
print(f'OK: T = {T}, seed {SEED}, {MOVES} attacks answered:', ', '.join(f'{k} {seen[k]}' for k in sorted(seen)))
