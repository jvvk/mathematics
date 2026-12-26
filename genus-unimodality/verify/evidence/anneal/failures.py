import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
"""Where do log-concavity failures sit?  For the 371 non-LC T_{s,r} (r<24, s<90) and 2,000 seeded pair products:
record min over failures k of log(c[k]/c[k-1]) (slope just below the failure) and whether any failure is at or past the mode."""
import math, random
from zk import Zforest, is_lc, is_unimodal
def T(s, r): return (0, (((r, ()), s),))
def fails(c):
    m = max(range(len(c)), key=lambda i: c[i])
    out = []
    for k in range(1, len(c) - 1):
        if c[k] * c[k] < c[k - 1] * c[k + 1]:
            out.append((math.log(c[k]) - math.log(c[k - 1]), k >= m))
    return out
bad = [(s, r) for r in range(1, 24) for s in range(1, 90) if not is_lc(Zforest(((T(s, r), 1),)))]
print("non-LC T_{s,r}:", len(bad), "r range", min(r for s, r in bad), max(r for s, r in bad))
allf = [f for s, r in bad for f in fails(Zforest(((T(s, r), 1),)))]
print("single trees: failures", len(allf), "min slope below", round(min(f[0] for f in allf), 4), "any at/past mode:", any(f[1] for f in allf))
rng = random.Random(5); n = 0; mn = 1e9; past = False; nonuni = 0; nf = 0
for _ in range(2000):
    (s1, r1), (s2, r2) = rng.choice(bad), rng.choice(bad)
    c = Zforest(((T(s1, r1), 1), (T(s2, r2), 1))) if (s1, r1) != (s2, r2) else Zforest(((T(s1, r1), 2),))
    nonuni += not is_unimodal(c)
    for sl, p in fails(c):
        nf += 1; mn = min(mn, sl); past |= p
print("pair products: 2000, non-unimodal", nonuni, "failures", nf, "min slope below", round(mn, 4), "any at/past mode:", past)
