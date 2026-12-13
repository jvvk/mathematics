"""Check 25 projective tests (Claude 2026-12-13), index 12 (J = {12,13,14,17,18}), using s17proj.gpoly/divdiffs with
every listed slot mapped to a root variable (0 = literal zero). Finite quotient over F_1009 excludes the pattern;
mutant: drop each equation in turn, must become infinite."""
import subprocess
import sys
import sympy as sp
from s17proj import gpoly, divdiffs, Xs, S

J = (12, 13, 14, 17, 18)
CASES = {  # slots 7,8,9,10,11,15,16 -> root index (0 = literal zero); J slots are X0
    "(1,-2,-2,-2) x15=1: (1,1,2,2,2,1,3)": dict(zip((7, 8, 9, 10, 11, 15, 16), (1, 1, 2, 2, 2, 1, 3))),
    "(-6,0,-6,0): (1,2,0,2,0,0,3)": dict(zip((7, 8, 9, 10, 11, 15, 16), (1, 2, 0, 2, 0, 0, 3))),
}


def test(Ymap, drop=None):
    n = max(Ymap.values())
    Y = {k: (Xs[v] if v else sp.Integer(0)) for k, v in Ymap.items()}
    eqs = divdiffs(gpoly(J, Y), n)
    if drop is not None:
        eqs = eqs[:drop] + eqs[drop + 1:]
    vars_ = ",".join(str(v) for v in Xs[: n + 1])
    src = f"ring R = 1009, ({vars_}), dp; ideal I = {', '.join(S(e) for e in eqs)}; ideal G = std(I); print(string(dim(G)) + \" \" + string(vdim(G))); quit;"
    o = subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=1800).stdout.split()
    return int(o[0]), int(o[1]), len(eqs)


fail = False
for name, Ymap in CASES.items():
    d, v, ne = test(Ymap)
    fail |= d != 0
    print(f"{name}: dim {d}, vdim {v} ({'finite: excluded' if d == 0 else 'NOT finite'}), equations {ne}", flush=True)
    for k in range(ne):
        dm, vm, _ = test(Ymap, k)
        print(f"   mutant drop eq {k}: dim {dm} ({'infinite: detected' if dm > 0 else 'still finite: NOT detected'})", flush=True)
        fail |= dm <= 0
sys.exit(1 if fail else 0)
