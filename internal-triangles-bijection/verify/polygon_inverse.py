"""The inverse Psi exactly as written in the paper (paper/internal.tex, Section 4), checked against Phi from polygon_bijection.py."""
import itertools, sys
from math import comb
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from polygon_bijection import bar, encode_right, internal, triangulations  # noqa: E402
if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")

def tri_from_dyck(w, x):
    """Corollary 6 inverse: Dyck word w -> triangulation of [x, x + |w|/2 + 1]."""
    if not w:
        return set()
    h = 0
    for i, ch in enumerate(w):
        h += 1 if ch == "U" else -1
        if h == 0:
            break
    A, B = w[1:i], w[i + 1:]
    c = x + 1 + len(A) // 2
    y = c + 1 + len(B) // 2
    return {(x, c, y)} | tri_from_dyck(A, x) | tri_from_dyck(B, c)

def psi(W, n):
    lv = [0]
    for ch in W:
        lv.append(lv[-1] + (1 if ch == "U" else -1))
    last0 = max(i for i, v in enumerate(lv) if v == 0)
    B, rest = W[:last0], W[last0:]
    lr = [0]
    for ch in rest:
        lr.append(lr[-1] + (1 if ch == "U" else -1))
    taus = [max(i for i, v in enumerate(lr) if v == -j) for j in range(1, 6)]
    E, start = [], 1
    for t in taus:
        E.append(bar(rest[start:t])); start = t + 1          # Lemma 8
    exc, i = [], 0                                          # Lemma 7
    while i < len(B):
        h, j = 0, i
        while True:
            h += 1 if B[j] == "U" else -1; j += 1
            if h == 0: break
        e = B[i:j]
        exc.append(("left", e[1:-1]) if e[0] == "U" else ("right", bar(e[1:-1])))
        i = j
    f = [len(a) // 2 for a in E]
    # inside out, with a = 0 provisionally
    a = 0; c = a + f[0] + 1; y1 = c + f[1] + 1; y = y1 + f[2] + 1; y2 = y + f[3] + 1; b = y2 + f[4] + 1
    T = {(a, c, b), (c, y, b), (c, y1, y), (y, y2, b)}
    for (r, wd) in zip([(a, c), (c, y1), (y1, y), (y, y2), (y2, b)], E):
        T |= tri_from_dyck(wd, r[0])
    x, yy = a, b
    for d, wd in reversed(exc):                              # enlarge region by region
        g = len(wd) // 2
        if d == "left":   # region left behind lies to the right: [yy, yy+g+1]
            T |= {(x, yy, yy + g + 1)} | tri_from_dyck(wd, yy); yy = yy + g + 1
        else:             # region left behind lies to the left: [x-g-1, x]
            T = {(t[0], t[1], t[2]) for t in T}
            T |= {(x - g - 1, x, yy)} | tri_from_dyck(wd, x - g - 1); x = x - g - 1
    shift = -x
    T = frozenset((p + shift, q + shift, r + shift) for p, q, r in T)
    D = (c + shift, y + shift, b + shift)
    assert yy - x == n + 1
    return T, D

for n in range(4, 11):
    N = n + 2
    pairs = [(T, D) for T in triangulations(0, N - 1) for D in T if internal(D, N) and encode_right(T, D, N) is not None]
    for T, D in pairs:
        W = encode_right(T, D, N)
        assert psi(W, n) == (T, D), ("Psi o Phi != id", n, sorted(T), D)
    words = 0
    for pos in itertools.combinations(range(2 * n - 3), n - 4):
        W = "".join("U" if i in pos else "D" for i in range(2 * n - 3))
        T, D = psi(W, n)
        assert encode_right(T, D, N) == W, ("Phi o Psi != id", n, W)
        words += 1
    assert len(pairs) == words == comb(2 * n - 3, n - 4)
    print(f"n={n}: Psi o Phi = id on {len(pairs)} type-R pairs; Phi o Psi = id on all {words} words")
