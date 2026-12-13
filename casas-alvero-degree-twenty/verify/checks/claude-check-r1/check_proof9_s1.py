"""Claude's independent check of PROOF9 Section 1 (labels at 5, centroid sets at 19, linear forms). 2026-12-12."""
from math import comb
from itertools import product, combinations
N = 20
M = comb(20, 10)
# multipliers in D = (H10 - M f/x^10)/5 for b_i x^(i-10), i = 9..19
mult = {}
for i in range(9, 20):
    num = comb(20, i) * (comb(i, 10) - M)
    if i == 15: continue
    assert num % 5 == 0, i
    mult[i] = (num // 5) % 5
print("D multipliers mod 5:", mult)

labels = set()
idx = list(range(9, 19))
for c0 in (0, 1):
    for s in product((0, 1, 4), repeat=10):
        S = dict(zip(idx, s))
        if S[9] == 0 or S[10] == 0 or S[15] != 0: continue
        b = {20: 1, 19: (-c0) % 5}
        ok = True
        for k in range(18, 8, -1):
            val = (-sum(comb(N - k, i - k) * b[i] * pow(S[k], i - k, 5) for i in range(k + 1, N + 1))) % 5
            if k == 10:
                if val != 4: ok = False; break   # order-10 equation must give b10 = -1
            if k == 15 and val != 0: ok = False; break
            b[k] = val
        if not ok: continue
        s10 = S[10]; inv = pow(s10, 3, 5)  # s^-1 = s^3 for s in F5*
        D = sum(mult[i] * b[i] * pow(s10, i - 10, 5) for i in range(10, 20) if i != 15) + mult[9] * b[9] * inv
        if D % 5: continue
        labels.add((c0, s))
print("labels:", len(labels))

# centroid sets at 19: K = 9..18, c = 1, b19 = -1, b_i = 0 for i < 9
K = list(range(9, 19))
def recur(J, init):
    b = {i: 0 for i in range(9, 21)}; b.update(init)
    for j in sorted(J, reverse=True):
        b[j] = -sum(comb(N - j, i - j) * b[i] for i in range(j + 1, N + 1))
    return b
sets = []
for r in range(len(K) + 1):
    for J in combinations(K, r):
        B = recur(J, {20: 1, 19: -1})
        S_ = sum(comb(N, i) * B[i] for i in range(9, 21))
        assert S_ % 19 == 0
        if S_ % 361 == 0: sets.append((J, B))
print("integral-E sets:", len(sets))
kept = []
for n, (J, B) in enumerate(sets):
    cnt = sum(1 for (c0, s) in labels if all(s[i - 9] == (c0 % 5 if c0 else 0) for i in J))
    if cnt == 0: continue
    w = {}
    for k in K:
        if k in J: continue
        Pk = recur([j for j in J if j < k], {k: 1})
        t = sum(comb(N, i) * Pk[i] for i in range(9, 19)); assert t % 19 == 0
        w[k] = t // 19
    L = {i: (-w[i] * (20 - i) * B[i + 1]) % 19 for i in K if i not in J}
    L = {i: v for i, v in L.items() if v}
    kept.append(n); print(n, J, cnt, "linear", L)
print("kept:", kept)
# outcome (referee fix round 2026-12-13): the fourteen compatible sets of Check 5
import sys
ok = kept == [0, 1, 3, 4, 6, 7, 11, 14, 16, 19, 22, 25, 28, 33]
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
