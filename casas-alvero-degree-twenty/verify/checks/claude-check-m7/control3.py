"""Control for lift3 (Claude, 2026-12-13): on ordinary (nonsingular) lift7 branches, solve3 in S = q^(1/2) must give the
same witness series as lift7.solve in q (odd S coefficients zero) and the same E coefficients."""
import json, random
from itertools import product
from lift7 import LEAVES, groups, parse, Eng
from lift3 import Eng3, solve3
random.seed(1)
Gs = groups(); checked = 0; bad = 0; sing = 0
for idx in range(0, len(LEAVES), 37):
    J, r, u, d, a = LEAVES[idx]
    Fl, uu, roots = next(g for g in Gs[r] if r != 9 or str(g[1]) == u)
    e7, e3 = Eng(J, r, Fl, roots), Eng3(J, r, Fl, roots)
    asg = {int(k): parse(v, e7.F) for k, v in a.items()}
    new = [k for k in e7.off if k not in asg and e7.gap[k] <= d]
    for vals in list(product(e7.dom, repeat=len(new)))[:6]:
        a2 = dict(asg); a2.update(zip(new, vals))
        res = {k: x for k, x in a2.items() if x != 0}
        fixed = {k for k, x in res.items() if x == 1} if r == 7 else {7}
        l = min(e7.N - 1, d + 2)
        Z7 = e7.solve(res, fixed, l)
        if Z7 == "singular": sing += 1; continue
        kinds = {k: ("fix" if k in fixed else "gen") for k in res}
        sols, und = solve3(e3, kinds, res, 2 * l - 1)
        assert len(sols) == 1 and not und, (idx, und)
        Z3 = sols[0]
        for k in res:
            c7 = Z7[k].coeffs() + [e7.F(0)] * 40; c3 = Z3[k].coeffs() + [e7.F(0)] * 80
            if any(c3[2 * j] != c7[j] for j in range(l)) or any(c3[2 * j + 1] != 0 for j in range(l - 1)): bad += 1
        E7 = e7.E(e7.bs(e7.Ys(Z7, l + 1), l + 1), l + 1)
        E3 = e3.ES(Z3, 2 * l)
        if any(E3[2 * j] != E7[j] for j in range(l + 1)) or any(E3[2 * j + 1] != 0 for j in range(l)): bad += 1
        checked += 1
print("control3: branches", checked, "mismatches", bad, "singular skipped", sing)
import sys
if bad or not checked: print("FAIL: lift3 and lift7 disagree, or nothing was checked")
sys.exit(1 if bad or not checked else 0)
