"""Claude's independent recomputation of the finite data in Codex PROOF10.md (2026-12-12). No Codex code used."""
from math import comb
from itertools import combinations
P = 19
K = [10, 11, 12, 13, 14, 16, 17, 18]

def recur(J, init):
    """init: dict of fixed b values (others 0). Fill b_j for j in J (descending) by N_j(1) = 0."""
    b = {i: 0 for i in range(10, 21)}
    b.update(init)
    for j in sorted(J, reverse=True):
        b[j] = -sum(comb(20 - j, i - j) * b[i] for i in range(j + 1, 21))
    return b

ROWS = {  # 5-adic table (verified earlier, LEDGER L6): ybar_10 = s, ybar_16, ybar_17, ybar_18
    'A': (1, 1, 0, 1), 'B': (1, 1, 1, 0), 'C': (1, -1, -1, 0),
    'D': (-1, 1, -1, 1), 'E': (-1, -1, 0, -1), 'F': (-1, -1, -1, -1)}
IDX = (10, 16, 17, 18)

hits = []
for r in range(len(K) + 1):
    for J in combinations(K, r):
        B = recur(J, {20: 1, 19: -1})
        S = sum(comb(20, i) * B[i] for i in range(10, 21))
        assert S % 19 == 0
        if S % 361: continue
        E = S // 361
        rows = [n for n, row in ROWS.items() if all(row[IDX.index(k)] == 1 for k in J if k in IDX)]
        w = {}
        for k in K:
            if k in J: continue
            Pk = recur([j for j in J if j < k], {k: 1})
            # P_{ik}: entries at 19, 20 zero; recursion only fills j in J below k
            t = sum(comb(20, i) * Pk[i] for i in range(10, 19))
            assert t % 19 == 0
            w[k] = (t // 19) % 19
        hits.append((J, rows, E, [B[j] % 19 for j in J], w))

print("integral-E subsets:", len(hits))
for J, rows, E, BJ, w in hits:
    print(J, "rows", "".join(rows) or "-", "E", E, "E mod19", E % 19, "B_J", BJ, "w", w)

# Exceptional-case constants
A = lambda i: comb(20, i) // 19
print("A10,A11 mod19:", A(10) % 19, A(11) % 19, " A11-10A10:", (A(11) - 10 * A(10)) % 19, " A10*(-10):", (-10 * A(10)) % 19)
Bx = recur([11, 13, 16, 18], {20: 1, 19: -1})
print("B11,B13,B16,B18 mod19:", [Bx[i] % 19 for i in (11, 13, 16, 18)], "B18 exact", Bx[18])
P1117 = recur([11, 13, 16], {17: 1})[11]
print("P_{11,17} mod 19:", P1117 % 19)

def pmod(c): return [x % P for x in c]
def pdivmod(a, b):
    a = pmod(a)[:]; out = [0] * max(1, len(a) - len(b) + 1); inv = pow(b[-1], P - 2, P)
    while len(a) >= len(b) and any(a):
        if a[-1] == 0: a.pop(); continue
        c = a[-1] * inv % P; d = len(a) - len(b); out[d] = c
        for i, x in enumerate(b): a[i + d] = (a[i + d] - c * x) % P
        a.pop()
    while a and a[-1] == 0: a.pop()
    return out, a
def pgcd(a, b):
    a = pmod(a); b = pmod(b)
    while a and a[-1] == 0: a.pop()
    while b and b[-1] == 0: b.pop()
    while b:
        a, b = b, pdivmod(a, b)[1]
    inv = pow(a[-1], P - 2, P); return [x * inv % P for x in a]
def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] = (r[i + j] + x * y) % P
    return r
def ppow(a, n):
    r = [1]
    for _ in range(n): r = pmul(r, a)
    return r
def compose(Hc, inner):  # H(inner(z))
    r = [0]
    for k, c in enumerate(Hc):
        t = [c * x for x in ppow(inner, k)]
        r = [((r[i] if i < len(r) else 0) + (t[i] if i < len(t) else 0)) % P for i in range(max(len(r), len(t)))]
    return r
H = [-2, -5] + [0] * 7 + [7]           # 7z^9 - 5z - 2
print("gcd(H,15+3z):", pgcd(H, [15, 3]), " gcd(H,15+2z):", pgcd(H, [15, 2]))
inner = [(-10 * 15) % P, (-10 * 3) % P]  # z17 = -10(15+3z)
print("gcd(H(z), H(-10(15+3z))):", pgcd(H, compose(H, inner)))
Hv = lambda z: (7 * z**9 - 5 * z - 2)
print("H(2) =", Hv(2), "mod19", Hv(2) % 19, " H'(2) mod19:", (63 * 2**8 - 5) % 19)
u = (7 * 2**9 * pow((63 * 2**8 - 5) % 19, P - 2, P)) % P
print("u =", u)
print("first-order: 15+3*0+2*2 =", (15 + 4) % 19, "  linear coeff -10*B11*w10 - 6*w17 mod19 =", (-10 * 17 * 15 - 6 * 12) % 19)
print("second order const:", (15 * 60 * 3 + 12 * (12 - 3 * u)) % 19, " z14^2 coeff:", (-8 * 15 * 16) % 19)
print("10^4 mod 19:", pow(10, 4, 19), " squares of solutions of z^2=10:", [z for z in range(19) if z * z % 19 == 10])
print("2^9 mod 19:", pow(2, 9, 19), "  ninth roots of unity mod 19:", sorted(z for z in range(1, 19) if pow(z, 9, 19) == 1))

# Outcome assertions (2026-12-13, referee fix round): the paper's Check 4 table and the special-case constants.
import sys
PAPER = {(10, 11): -32615, (10, 12): -154165, (10, 12, 13, 16, 17): 8210150, (10, 11, 12, 16, 18): 2302850,
         (10, 11, 12, 13, 16, 17): -2309450, (10, 11, 13, 14, 16, 18): -7879300, (11, 13, 16, 18): -1325324}
got = {J: E for J, rows, E, BJ, w in hits if rows}
ok = len(hits) == 12 and got == PAPER
ok &= pgcd(H, [15, 3]) == [1] and pgcd(H, compose(H, inner)) == [1] and Hv(2) % 19 == 0 and pow(2, 9, 19) == 18
print("PASS" if ok else f"FAIL: compatible sets {got}")
sys.exit(0 if ok else 1)
