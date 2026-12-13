"""Check 21, index 3 (J = 11,13,16,18), D = 0 branch with outer linear slots (Claude 2026-12-13). Exact witness
pattern forced by the valuation analysis: y7 = y8 = y10 = q (simple label 1 at the D = 0 tuple), y9 = 0 (label 0,
h(0) != 0), y17 = r0 and y12 = y15 = s (the outer residues 1 and -1, simple roots of 1 - z^8), y14 free:
0, q, r0, s or a new root. Projective exact-pattern test (s17proj.gpoly / divdiffs, F_1009): finite quotient => the
only zero is the origin => no characteristic-0 example with this pattern, whatever the valuations.
Mutant: drop each equation in turn for the y14 = 0 case; must become infinite."""
import subprocess
import sympy as sp
from s17proj import gpoly, divdiffs, Xs, S

J = (11, 13, 16, 18)
base = {7: 1, 8: 1, 10: 1, 9: 0, 17: 2, 12: 3, 15: 3}
CASES = {f"y14 = {lab}": {**base, 14: v} for lab, v in (("0", 0), ("q", 1), ("r0", 2), ("s", 3), ("new", 4))}


def test(Ymap, drop=None):
    n = max(Ymap.values())
    Y = {k: (Xs[v] if v else sp.Integer(0)) for k, v in Ymap.items()}
    eqs = divdiffs(gpoly(J, Y), n)
    if drop is not None:
        eqs = eqs[:drop] + eqs[drop + 1:]
    vars_ = ",".join(str(v) for v in Xs[: n + 1])
    src = f"ring R = 1009, ({vars_}), dp; ideal I = {', '.join(S(e) for e in eqs)}; ideal G = std(I); print(string(dim(G)) + \" \" + string(vdim(G))); quit;"
    o = subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=2400).stdout.split()
    return int(o[0]), int(o[1]), len(eqs)


for name, Ymap in CASES.items():
    d, v, ne = test(Ymap)
    print(f"{name}: dim {d}, vdim {v} ({'finite: excluded' if d == 0 else 'NOT finite'}), equations {ne}", flush=True)
for k in range(4):
    dm, vm, _ = test(CASES["y14 = 0"], k)
    print(f"   mutant (y14 = 0) drop eq {k}: dim {dm} ({'infinite: detected' if dm > 0 else 'still finite: NOT detected'})", flush=True)
