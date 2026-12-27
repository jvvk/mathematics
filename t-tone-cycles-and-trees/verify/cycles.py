"""Section 2 of the paper, tested from the definitions. Standard library only.

    python3 -I cycles.py            overlaps for m <= 40, colourings for t = 2, ..., 6
Exit code 0 only if every check passes. No proof depends on this program.
"""
import sys
from collections import deque
from math import lcm


def need(ok, message):
    if not ok:
        sys.exit("FAILED: " + message)


def slots(m, r):
    """Slots (arrive by x, leave by y, copy)."""
    return [(x, y, 0) for x in range(2, m + 1) for y in range(2, m + 1) if x + y >= m + 2] + \
           [(m + 1, m + 1, i + 1) for i in range(r)]


def bound(t):
    return sum(max(0, t - i * (i - 1) // 2) for i in range(t + 3))


def overlaps(m, r):
    """Lemmas 2.1 and 2.2, for all d up to max(t + 1, 3m + 3)."""
    s, t = slots(m, r), m * (m - 1) // 2 + r
    need(len(s) == t, f"t colours at a vertex, m={m} r={r}")
    need(sum(x for x, _, _ in s) == bound(t), f"K_t colours, m={m} r={r}")
    for d in range(1, max(t + 1, 3 * m + 3) + 1):
        T = sum(d % (x + y) in (0, y) for x, y, _ in s)
        need(T == d - 1 if d <= m else T == r if d == m + 1 else T <= d - 2, f"overlap m={m} r={r} d={d}")


def colouring(m, r, residue):
    """Build a colouring of C_n by Section 2 for the first long enough n = residue mod M (M the period), and test it."""
    S, t = slots(m, r), m * (m - 1) // 2 + r
    col = [(s, j) for s in S for j in range(s[0])]           # arrives in slot s after j steps
    num = {c: i for i, c in enumerate(col)}
    turn = lambda s: (s[1], s[0], s[2])
    step = [num[(s, j - 1)] if j else num[(turn(s), s[1] - 1)] for s, j in col]
    M = 1
    for x, y, _ in S:
        M = lcm(M, x + y)
    at = [list(range(len(col)))]                              # at[v][c]: state of colour c at vertex v
    for _ in range(M - 1):
        at.append([step[c] for c in at[-1]])
    X = [[c for c in range(len(col)) if col[at[v][c]][1] == 0] for v in range(M)]
    # exchanges of a colour of the block {m} with a colour it meets
    adj = {c: {} for c in range(len(col))}
    for v in range(M):
        h = next(c for c in X[v] if col[at[v][c]][0] == (m, m, 0))
        for c in X[v]:
            if c != h:
                adj[h].setdefault(c, v)
                adj[c].setdefault(h, v)

    def path(a, b):
        prev, queue = {a: a}, deque([a])
        while queue:
            c = queue.popleft()
            for e in adj[c]:
                if e not in prev:
                    prev[e] = c
                    queue.append(e)
        need(b in prev, "exchanges connect all colours")
        p = [b]
        while p[-1] != a:
            p.append(prev[p[-1]])
        return p[::-1]

    def attempt(n):
        rho = at[n % M]                                       # rho X(v) = X(v - n)
        cur, word = list(rho), []
        for c in range(len(col)):                             # write rho as a product of exchanges
            if cur[c] != c:
                a, b = c, cur[c]
                cur = [b if z == a else a if z == b else z for z in cur]
                p = path(a, b)
                edges = list(zip(p, p[1:]))
                word += edges + edges[-2::-1]
        cuts, pos = {}, t
        for a, b in word:
            pos += (adj[a][b] - pos) % M
            cuts[pos] = (a, b)
            pos += t
        return cuts, pos + 1

    n = residue % M
    while n <= 2 * t or attempt(n)[1] > n:
        n += M
    cuts, _ = attempt(n)
    R, f = list(range(len(col))), []
    for v in range(n):
        f.append(frozenset(R[c] for c in X[v % M]))
        if v in cuts:
            a, b = cuts[v]
            R[a], R[b] = R[b], R[a]
    need(len(set().union(*f)) <= bound(t), "number of colours")
    for u in range(n):
        need(len(f[u]) == t, "t colours at each vertex")
        for d in range(1, t + 1):
            need(len(f[u] & f[(u + d) % n]) < d, f"t={t} n={n} u={u} d={d}")
    return t, n, len(cuts)


if __name__ == "__main__":
    for m in range(2, 41):
        for r in range(m):
            overlaps(m, r)
    print("overlaps: m = 2..40, every r, every distance up to max(t+1, 3m+3)")
    for m, r in ((2, 1), (3, 0), (3, 1), (3, 2), (4, 0)):
        for residue in (1, 2, -1):
            t, n, k = colouring(m, r, residue)
            need(k > 0, "the test uses exchanges")
            print(f"t = {t}: cycle of length {n} coloured with {k} exchanges")
