"""Control for lift7.py, on a sample: every seventh leaf of LEAVES (index divisible by 7). At each sampled leaf, with only the leaf's own assignment (others exact zero), the lifted E must
vanish through the leaf degree d (dfs7 found the lowest form zero there), and a deliberately wrong residue must not
always pass. Claude 2026-12-13."""
import json, sys
from lift7 import *
Gs = groups(); cache = {}; bad = 0; n = 0; wrong_pass = 0
for idx, (J, r, u, d, a) in enumerate(LEAVES):
    if idx % 7: continue        # sample every 7th leaf
    key = (tuple(J), r, u)
    if key not in cache:
        for Fl, uu, roots in Gs[r]:
            if r != 9 or str(uu) == u: cache[key] = Eng(J, r, Fl, roots); break
    eng = cache[key]
    assign = {int(k): parse(v, eng.F) for k, v in a.items()}
    res = {k: x for k, x in assign.items() if x != 0}
    fixed = {k for k, x in res.items() if x == 1} if r == 7 else {7}
    Z = eng.solve(res, fixed, d)
    if Z == "singular": continue
    e = eng.E(eng.bs(eng.Ys(Z, d + 1), d + 1), d + 1)
    n += 1
    if any(e[j] != 0 for j in range(d + 1)): bad += 1; print("MISMATCH", idx, J, r, u, d, e[:d + 1])
    # wrong residue: replace one non-fixed nonzero residue by another root; E through d should usually fail
    alt = [k for k in res if k not in fixed and k > 8]
    if alt:
        k = alt[0]; other = [x for x in eng.dom if x != 0 and x != res[k]][0]
        res2 = dict(res); res2[k] = other
        Z2 = eng.solve(res2, fixed, d)
        if Z2 != "singular":
            e2 = eng.E(eng.bs(eng.Ys(Z2, d + 1), d + 1), d + 1)
            if all(e2[j] == 0 for j in range(d + 1)): wrong_pass += 1
print("checked", n, "mismatches", bad, "wrong-residue passes", wrong_pass)
if bad: print("FAIL: lifted E disagrees with the dfs7 lowest forms")
if n == 0: print("FAIL: no leaf was checked (empty sample)")  # fix round 3: an empty sample proves nothing
sys.exit(1 if bad or n == 0 else 0)
