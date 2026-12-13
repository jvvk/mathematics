"""Claude's independent check of PROOF8 Section 1 sieve (multiplicity 8). 2026-12-12.
5-adic labels, 19-adic integral centroid sets, compatibility, r-groups."""
from math import comb
from itertools import product, combinations
from collections import Counter
import json
N = 20; M10 = comb(20, 10)
# (a) D = (N10-ish - C(20,10) f/x^10)/5 at the unit witness y10: multiplier of b_i y^(i-10)
mult = {}
for i in range(8, 21):
    num = (comb(i, 10) - M10) * comb(20, i)
    if i == 15:
        print("i=15 multiplier/5 mod 5 (term killed by v(b15)>=3/2):", (num % 25) // 5 if num % 5 == 0 else "not div by 5", num % 5)
        continue
    assert num % 5 == 0, i
    mult[i] = (num // 5) % 5
print("D multipliers mod 5:", mult)
# v_5 facts at 5 for g = f/x^8: C(20,8), C(20,9) divisible by 5, C(20,10) unit
print("C(20,8),C(20,9),C(20,10) mod 5:", comb(20,8) % 5, comb(20,9) % 5, comb(20,10) % 5)
labels = []
idx = list(range(8, 19))
for c0 in (0, 1):
    for s in product((0, 1, 4), repeat=len(idx)):
        S = dict(zip(idx, s))
        if S[10] == 0 or S[15] != 0: continue
        b = {20: 1, 19: (-c0) % 5}
        ok = True
        for k in range(18, 7, -1):
            val = (-sum(comb(N - k, i - k) * b[i] * pow(S[k], i - k, 5) for i in range(k + 1, N + 1))) % 5
            if k == 10 and val != 4: ok = False; break
            if k == 15 and val != 0: ok = False; break
            b[k] = val
        if not ok: continue
        sv = S[10]; inv = pow(sv, 3, 5)
        D = sum(mult[i] * b[i] * pow(sv, i - 10, 5) for i in range(10, 21) if i != 15) \
            + mult[9] * b[9] * inv + mult[8] * b[8] * inv * inv
        # compare with PROOF8's closed form 1+3b16+s b17+b18-3c0 s-2 s b9-4 b8
        cf = (1 + 3*b[16] + sv*b[17] + b[18] - 3*c0*sv - 2*sv*b[9] - 4*b[8]) % 5
        assert (D % 5 == 0) == (cf == 0), (D % 5, cf)
        if D % 5: continue
        labels.append((c0, s))
print("labels:", len(labels))
# (c) 19-adic sets
K = list(range(8, 19))
def recur(J, init):
    b = {i: 0 for i in range(8, 21)}; b.update(init)
    for j in sorted(J, reverse=True):
        b[j] = -sum(comb(N - j, i - j) * b[i] for i in range(j + 1, N + 1))
    return b
sets = []
for n in range(len(K) + 1):
    for J in combinations(K, n):
        B = recur(J, {20: 1, 19: -1})
        S_ = sum(comb(N, i) * B[i] for i in range(8, 21))
        assert S_ % 19 == 0
        if S_ % 361 == 0: sets.append((J, B, S_ // 361))
print("integral-E sets:", len(sets))
kept = []
for J, B, E in sets:
    cnt = sum(1 for (c0, s) in labels if all(s[i - 8] == c0 for i in J))
    if cnt == 0: continue
    r = min(i for i in J if B[i] % 19)
    kept.append((J, r, cnt, E))
print("compatible:", len(kept))
print("r counts:", sorted(Counter(r for _, r, _, _ in kept).items()))
print("r=8,9 groups have r = min J:", all(r == min(J) for J, r, _, _ in kept if r in (8, 9)))
rest = sorted([k for k in kept if k[1] not in (8, 9)], key=lambda k: (len(k[0]), k[0]))
print("remaining 18 (index, J, r, #labels):")
for n, (J, r, cnt, E) in enumerate(rest): print(n, J, r, cnt)
json.dump({"labels": labels, "kept": [(list(J), r) for J, r, _, _ in kept]}, open("s1.json", "w"))
