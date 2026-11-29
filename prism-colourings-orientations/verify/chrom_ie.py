"""Check each step of the inclusion-exclusion proof of the chromatic polynomial by brute force.
Gap types: F (free: any next column), T (re-choose top: top any colour != bottom), Bt (re-choose bottom), S (stay).
Sign: F, S positive; T, Bt negative. chi(q) = signed count of (type word, closed column sequence)."""
from itertools import product


if not __debug__:
    raise SystemExit("FAIL: assertions are required; do not run under python -O")

def cols(q):
    return [(a, b) for a in range(q) for b in range(q) if a != b]


def step(c, ty, q):
    a, b = c
    if ty == 'F': return cols(q)
    if ty == 'T': return [(x, b) for x in range(q) if x != b]
    if ty == 'B': return [(a, y) for y in range(q) if y != a]
    return [c]


def closed(word, q):
    """number of closed column sequences compatible with the type word (gap i uses word[i])."""
    tot = 0
    for c0 in cols(q):
        cur = {c0: 1}
        for ty in word:
            new = {}
            for c, k in cur.items():
                for d in step(c, ty, q): new[d] = new.get(d, 0) + k
            cur = new
        tot += cur.get(c0, 0)
    return tot


def chi(n, q):
    return (q*q - 3*q + 3)**n + (q - 1)*(3 - q)**n + (q - 1)*(1 - q)**n + q*q - 3*q + 1


def runs(w):
    m = len(w)
    return sum(1 for i in range(m) if w[i] != w[i - 1])


for q in (2, 3, 4):
    for n in (2, 3, 4):
        # (0) the expansion counts proper colourings
        signed = sum((-1)**sum(t in 'TB' for t in w) * closed(w, q) for w in product('FTBS', repeat=n))
        assert signed == chi(n, q), (n, q)
        # (1) words with a free gap: (q^2-3q+3)^n - (3-2q)^n
        withF = sum((-1)**sum(t in 'TB' for t in w) * closed(w, q) for w in product('FTBS', repeat=n) if 'F' in w)
        assert withF == (q*q - 3*q + 3)**n - (3 - 2*q)**n
    for m in range(1, 6):
        for w in product('TB', repeat=m):
            r = runs(w); f = closed(w, q)
            if r == 0: assert f == q * (q - 1)**m          # one letter only
            else: assert r % 2 == 0 and f == (q - 1)**(m - r) * ((q - 1)**r + (q - 1)), (w, q)
        # (3) parity sum over cyclic {T,B}-words of (q-1)^{m-r} with r >= 2, plus the two constant words
        s = sum(closed(w, q) for w in product('TB', repeat=m))
        assert s == 2**m * (q - 1)**m + (q - 1) * (q**m + (q - 2)**m), (m, q)
print('all steps verified: q = 2..4, n = 2..4, m = 1..5')
