"""chi(q) = (q^2-3q+3)^n - (3-2q)^n + (-1)^n W_n, W_n = closed walks of length n on ordered distinct colour pairs,
each step: stay, or change one coordinate to a colour unused by the pair."""
from itertools import product


if not __debug__:
    raise SystemExit("FAIL: assertions are required; do not run under python -O")

def W(n, q):
    states = [(a, b) for a in range(q) for b in range(q) if a != b]
    idx = {s: i for i, s in enumerate(states)}
    nxt = []
    for a, b in states:
        L = [(a, b)] + [(c, b) for c in range(q) if c not in (a, b)] + [(a, c) for c in range(q) if c not in (a, b)]
        nxt.append([idx[s] for s in L])
    tot = 0
    for s0 in range(len(states)):
        cur = {s0: 1}
        for _ in range(n):
            new = {}
            for s, c in cur.items():
                for t in nxt[s]: new[t] = new.get(t, 0) + c
            cur = new
        tot += cur.get(s0, 0)
    return tot


def chi(n, q):
    return (q*q - 3*q + 3)**n + (q - 1)*(3 - q)**n + (q - 1)*(1 - q)**n + q*q - 3*q + 1


for n in range(2, 8):
    for q in range(2, 7):
        assert chi(n, q) == (q*q - 3*q + 3)**n - (3 - 2*q)**n + (-1)**n * W(n, q), (n, q)
        assert W(n, q) == (2*q - 3)**n + (q - 1)*(q - 3)**n + (q - 1)**(n + 1) + (q*q - 3*q + 1)*(-1)**n
print('reduction and W_n closed form verified n=2..7, q=2..6')


def brute_chi(n, q):
    # independent: count proper q-colourings of the prism C_n x K_2 directly (top i, bottom n+i)
    from itertools import product
    E = [(i, (i + 1) % n) for i in range(n)] + [(n + i, n + (i + 1) % n) for i in range(n)] + [(i, n + i) for i in range(n)]
    return sum(all(c[a] != c[b] for a, b in E) for c in product(range(q), repeat=2 * n))


for n in range(2, 6):
    for q in range(2, 5):
        assert brute_chi(n, q) == chi(n, q), (n, q)
print('chi matches a direct count of proper colourings, n=2..5, q=2..4')
