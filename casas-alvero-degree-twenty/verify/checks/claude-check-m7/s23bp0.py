"""Index 2 (J = {14,17,18}), the two bbar' = 0 rows (Claude, 2026-12-13): pure near-zero part of E by weight (near-zero
weight 2; displacements have valuation > 1/2, i.e. weight > 10, when bbar' = 0)."""
from s17gen import Epoly, rows
J = (14, 17, 18)
for I, r, Br, bp in rows(J):
    if bp: continue
    V, wt, E = Epoly(J, I, lambda k: 99 if k in I else 2, 20)
    zc = [k for k in V if k not in I]
    print("row I =", I, "r", r, "Bbar_r", Br, "near-zero slots", zc)
    for w in range(2, 21, 2):
        Pw = {tuple((V[j], e) for j, e in enumerate(mm) if e): c % 17 for mm, c in E.items()
              if c % 17 and sum(mm) and sum(e * x for e, x in zip(mm, wt)) == w}
        if Pw: print("   weight", w, Pw)
