"""Claude's independent check of Codex round-1 claims (2026-12-12). No Codex code used."""
from math import comb
from itertools import product

N = 20
# Lucas sets: indices i with C(20,i) nonzero mod p
for p in (2, 5, 19):
    print(p, [i for i in range(N + 1) if comb(N, i) % p])

# N_k coefficient formula: (20-k)!/20! * C(20,i) * i!/(i-k)! == C(20-k, i-k)
from math import factorial as F
assert all(F(N-k)*comb(N,i)*F(i) == comb(N-k,i-k)*F(N)*F(i-k) for k in range(N) for i in range(k, N+1))

# Step 3: reduction mod 5 over F5-bar, brute force over F_25 = F5[w]/(w^2-2) for B, C and T  (T = x^5 bijective)
def mul(a, b):  # (a0 + a1 w)(b0 + b1 w), w^2 = 2
    return ((a[0]*b[0] + 2*a[1]*b[1]) % 5, (a[0]*b[1] + a[1]*b[0]) % 5)
def add(*xs):
    return (sum(x[0] for x in xs) % 5, sum(x[1] for x in xs) % 5)
def sc(c, a): return ((c*a[0]) % 5, (c*a[1]) % 5)
F25 = [(a, b) for a in range(5) for b in range(5)]
Z, ONE = (0, 0), (1, 0)
sols = []
for B, C in product(F25, F25):
    if add(ONE, sc(4, C), B) != Z: continue                       # f(1) = 0
    fT = lambda T: mul(mul(T, T), add(mul(T, T), sc(4, mul(C, T)), B))
    n10 = lambda T: add(mul(T, T), sc(2, mul(C, T)), B)
    ok10 = any(fT(T) == Z and n10(T) == Z for T in F25)
    ok15 = fT(sc(4, C)) == Z                                       # root of N15 = T + C
    if ok10 and ok15: sols.append((B, C))
print("mod-5 (B,C) solutions over F25:", sols)                  # expect only B=-1, C=0
# (F25 suffices for the quadratic-in-T reasoning only as a sanity check; the hand proof is over F5-bar.)

# Step 4: D-bar coefficients
M = comb(20, 10)
print("M mod 25 =", M % 25)
D = {}
for i in range(10, 20):
    num = comb(20, i) * (comb(i, 10) - M)
    assert num % 5 == 0 or i == 15
    D[i] = (num // 5) % 5 if i != 15 else None
print("D coefficients /5 mod 5 (index i -> x^(i-10)):", D)

# Residue enumeration: ybar_k in {0,1,-1} for k = 19..16, descend b_k = -sum C(20-k,i-k) b_i y^(i-k) mod 5
rows = {}
for ys in product((0, 1, 4), repeat=4):           # y19, y18, y17, y16
    b = {20: 1}
    for k, y in zip((19, 18, 17, 16), ys):
        b[k] = (-sum(comb(N-k, i-k) * b[i] * pow(y, i-k, 5) for i in range(k+1, N+1))) % 5
    if b[19] != 4: continue                       # centroid 1  <=> b19 = -1
    if ys[3] == 0: continue                       # f^(16)(0) != 0  => y16 not 0
    for s in (1, 4):                              # residue of common root of f, N10
        # D-bar(s) with b10 = -1 exact residue, b11..b14 coefficients checked below, b15 = 0
        val = D[10] * 4                          # i = 10 term: coefficient * b10, b10 = -1
        val += sum(D[i] * b[i] * pow(s, i-10, 5) for i in (16, 17, 18, 19))
        lower = [D[i] for i in (11, 12, 13, 14)]
        assert all(c == 0 for c in lower), lower
        if val % 5 == 0:
            key = (s, tuple(b[k] for k in (16, 17, 18, 19)))
            rows.setdefault(key, set()).add((ys[3], ys[2], ys[1]))
sym = lambda x: x if x <= 2 else x - 5
for (s, t), ys in sorted(rows.items()):
    print("s=%2d b16..b19=%s  (y16,y17,y18) in %s" % (sym(s), tuple(map(sym, t)), sorted(tuple(map(sym, y)) for y in ys)))

# Step 5: e_4 of the other nine baseline roots
def e(k, xs):
    poly = [1]
    for x in xs:
        poly = [a + x*b for a, b in zip(poly + [0], [0] + poly)]
    return poly[k]
base = [1]*5 + [-1]*5
print("e1,e5 baseline:", e(1, base), e(5, base), " e4 without a 1:", e(4, base[1:]), " without a -1:", e(4, base[:5] + base[6:]))

# Witness mod 25
coef = {20: 1, 19: -20, 17: 2280, 16: -24225, 10: 151315164}
bw = {i: 0 for i in range(N+1)}
for i, c in coef.items():
    assert c % comb(N, i) == 0; bw[i] = c // comb(N, i)
print("witness b:", {i: v for i, v in bw.items() if v})
Fw = lambda x: sum(coef.get(i, 0) * x**i for i in range(N+1))
Nk = lambda k, x: sum(comb(N-k, i-k) * bw[i] * x**(i-k) for i in range(k, N+1))
bad = []
for k in range(1, N):
    y = next((y for y in (0, 1) if Nk(k, y) == 0 and Fw(y) % 25 == 0), None)
    if y is None: bad.append(k)
print("witness: indices with no y in {0,1}:", bad, "  F(1) mod 125 =", Fw(1) % 125)
