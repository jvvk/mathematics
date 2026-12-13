"""Independent sieve for multiplicity m in degree 20 (Claude 2026-12-12), from NOTE_CORE §1 definitions.
At 19: J subset of K = [m,18], witnesses 1 on J, 0 elsewhere, B20 = 1, B19 = -1; keep J with sum C(20,i) B_i = 0 mod 361.
At 5: labels s_i in {0,1,-1} for i in [m,18], s10 != 0, s15 = 0, c0 in {0,1}; recursion mod 5 with b19 = -c0;
require b10 = -1, b15 = 0 and equation (2). A set J survives if some label has s_i = c0 on J (and c0 = 1 when J is nonempty...
no: s_i = c0 on J exactly as stated). Report counts and r = first i in J... r = min{i in K : B_i unit mod 19}."""
import sys
from math import comb
from itertools import product
from collections import Counter
m = int(sys.argv[1])
K = list(range(m, 19))
def rec(wit, b19, mod=None):
    b = {20: 1, 19: b19}
    for k in range(18, m - 1, -1):
        v = -sum(comb(20 - k, i - k) * b[i] * wit[k] ** (i - k) for i in range(k + 1, 21))
        b[k] = v % mod if mod else v
    return b
sets = []
for mask in range(1 << len(K)):
    J = [K[i] for i in range(len(K)) if mask >> i & 1]
    B = rec({k: (1 if k in J else 0) for k in K}, -1)
    if sum(comb(20, i) * B[i] for i in range(m, 21)) % 361 == 0:
        r = min((i for i in K if B[i] % 19), default=None)
        sets.append((tuple(J), r))
print("m =", m, "sets at 19:", len(sets))
labels = []
for c0 in (0, 1):
    for lab in product((0, 1, -1), repeat=len(K)):
        s = dict(zip(K, lab))
        if s[10] == 0 or s.get(15, 0) != 0: continue
        b = rec(s, -c0, 5)
        if b[10] != 4 or b[15] != 0: continue
        e = (1 + 3 * b[16] + s[10] * b[17] + b[18] - 3 * c0 * s[10] - sum(comb(20, i) // 5 * b[i] * s[10] ** (10 - i) for i in range(m, 10))) % 5
        if e == 0: labels.append((c0, s))
print("labels at 5:", len(labels))
surv = [(J, r) for J, r in sets if any(all(s[k] == c0 for k in J) for c0, s in labels)]
print("after 5:", len(surv), "r counts:", sorted(Counter(r for _, r in surv).items(), key=lambda t: (t[0] is None, t[0])))
print("r = min J counts:", sorted(Counter(r for J, r in surv if J and r == min(J)).items()))
import json
json.dump({"labels": [[c0, [s[k] for k in K]] for c0, s in labels], "kept": [[list(J), r] for J, r in surv]}, open(f"sieve{m}.json", "w"))
with open(f"sieve{m}.txt", "w") as f:
    for J, r in surv: f.write(f"{r} {' '.join(map(str, J))}\n")
