"""Referee finding #8: recount labels and compatible sets for m=10,9,8,7 under explicit definitions.
Exits 1 if the counts printed in the paper's Check 2 are not reproduced under the stated definitions."""
from math import comb
from itertools import product, combinations
import sys
N = 20; M10 = comb(20, 10)
mult = {i: ((comb(i, 10) - M10) * comb(20, i) // 5) % 5 for i in range(7, 21) if i != 15}
def labels(m):
    idx = list(range(m, 19)); out = []
    for c0 in (0, 1):
        for s in product((0, 1, 4), repeat=len(idx)):
            S = dict(zip(idx, s))
            if S[10] == 0 or S[15] != 0: continue
            b = {20: 1, 19: (-c0) % 5}; ok = True
            for k in range(18, m - 1, -1):
                val = (-sum(comb(N - k, i - k) * b[i] * pow(S[k], i - k, 5) for i in range(k + 1, N + 1))) % 5
                if (k == 10 and val != 4) or (k == 15 and val != 0): ok = False; break
                b[k] = val
            if not ok: continue
            sv = S[10]; inv = pow(sv, 3, 5)
            D = sum(mult[i] * b[i] * pow(sv, i - 10, 5) for i in range(10, 21) if i != 15)
            D += sum(mult[i] * b[i] * pow(inv, 10 - i, 5) for i in range(m, 10))
            if D % 5: continue
            out.append((c0, S))
    return out
def sets19(m):
    K = [k for k in range(m, 19) if not (m == 10 and k == 15)]; res = []
    for n in range(len(K) + 1):
        for J in combinations(K, n):
            b = {i: 0 for i in range(m, 21)}; b[20] = 1; b[19] = -1
            for j in sorted(J, reverse=True):
                b[j] = -sum(comb(N - j, i - j) * b[i] for i in range(j + 1, N + 1))
            S_ = sum(comb(N, i) * b[i] for i in range(m, 21))
            if S_ % 361 == 0: res.append((J, b))
    return res
# the paper's Check 2 table: (labels, used, sets at 19, kept); m = 9 uses s_9 != 0, the others all labels
paper = {10: (2268, 2268, 12, 7), 9: (5427, 3159, 50, 14), 8: (15471, 15471, 119, 72), 7: (47319, 47319, 226, 153)}
bad = False
for m in (10, 9, 8, 7):
    L = labels(m)
    Lr = [x for x in L if any(x[1][i] for i in range(m, 10))] if m < 10 else L
    used = Lr if m == 9 else L
    st = sets19(m)
    kept = [J for J, b in st if any(all(S[i] == c0 for i in J) for c0, S in used)]
    restricted = [J for J, b in st if any(all(S[i] == c0 for i in J) for c0, S in Lr)]
    got = (len(L), len(used), len(st), len(kept))
    print(f"m={m}: labels {got[0]}, used {got[1]}, sets at 19 {got[2]}, kept {got[3]}, kept under the restriction {len(restricted)}")
    if m == 10:
        proj = sorted({(S[10], S[16], S[17], S[18]) for c0, S in L if c0 == 1 and S[16]})
        print("   m=10 projections (c0 = 1, s16 != 0):", proj)
        bad |= proj != [(1, 1, 0, 1), (1, 1, 1, 0), (1, 4, 4, 0), (4, 1, 4, 1), (4, 4, 0, 4), (4, 4, 4, 4)]
    if got != paper[m]:
        bad = True; print("   MISMATCH with the paper:", paper[m])
print("FAIL" if bad else "PASS")
sys.exit(1 if bad else 0)
