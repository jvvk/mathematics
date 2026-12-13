"""Projective exact-pattern test (Claude, 2026-12-13), after Codex NOTE_CORE section 9. Every near-zero witness is
literally 0; the centroid c = X0 is kept as a variable (b20 = 1, b19 = -X0), J slots take X0, slots in I minus J take
one of the at most two other cluster roots X1, X2. g = f / x^7; impose the successive divided differences
g[X0], g[X0,X1], g[X0,X1,X2] (homogeneous, integer coefficients). If the ideal has finite quotient dimension over
F_1009 its only zero is the origin; a characteristic-0 solution, scaled to minimum valuation 0 at a prime above 1009,
would reduce to a nonzero one. So 'finite' excludes the pattern. Usage: python3 s17proj.py '<json name -> [J, I, forced]>'."""
import json, subprocess, sys
import re
from itertools import product
from math import comb
import sympy as sp

x = sp.Symbol("x")
Xs = sp.symbols("X0 X1 X2 X3 X4")
S = lambda e: sp.sstr(sp.expand(e)).replace("**", "^")


def gpoly(J, Y):
    b = {20: sp.Integer(1), 19: -Xs[0]}
    for k in range(18, 6, -1):
        yk = Xs[0] if k in J else Y.get(k, 0)
        b[k] = sp.expand(-sum(comb(20 - k, i - k) * b[i] * yk ** (i - k) for i in range(k + 1, 21)))
    return sp.expand(sum(comb(20, i) * b[i] * x ** (i - 7) for i in range(7, 21)))


def divdiffs(g, n):
    """Successive divided differences g[X0], g[X0,X1], ..., g[X0..Xn] (Newton's table, exact polynomial division)."""
    out = []
    col = [sp.expand(g.subs(x, Xs[i])) for i in range(n + 1)]  # g[X_i]
    out.append(col[0])
    for lev in range(1, n + 1):
        col = [sp.expand(sp.cancel((col[i + 1] - col[i]) / (Xs[i + lev] - Xs[i]))) for i in range(len(col) - 1)]
        out.append(col[0])
    return out


def run(name, J, I, forced, drop=None):
    forced = {int(k): v for k, v in forced.items()}
    oc = [k for k in I if k not in J]
    free = [k for k in oc if k not in forced]
    res = []
    for vals in product(("X1", "X2"), repeat=len(free)):
        asg = dict(forced); asg.update(zip(free, vals))
        used = sorted(set(asg.values()))
        if not forced and used and used[0] != "X1":
            continue  # symmetry X1 <-> X2
        n = len(used)
        idx = {v: j + 1 for j, v in enumerate(used)}  # used roots become X1, X2 in order
        Y = {k: Xs[idx[v]] for k, v in asg.items()}
        eqs = divdiffs(gpoly(J, Y), n)
        if drop is not None:
            eqs = eqs[:drop] + eqs[drop + 1:]
        vars_ = ",".join(str(v) for v in Xs[: n + 1])
        src = (f"ring R = 1009, ({vars_}), dp; ideal I = {', '.join(S(e) for e in eqs)}; ideal G = std(I);"
               ' print(string(dim(G)) + " " + string(vdim(G))); quit;')
        rr = subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=1200)
        o = rr.stdout.split()
        if rr.returncode != 0 or len(o) != 2 or not all(re.fullmatch(r"-?\d+", x) for x in o):
            raise RuntimeError(f"Singular failed or gave malformed output: {rr.stdout[:200]} {rr.stderr[:200]}")
        tag = " ".join(f"{k}:{asg[k]}" for k in sorted(asg))
        res.append((tag, int(o[0]), int(o[1])))
    return res


if __name__ == "__main__":
    cases = json.loads(sys.argv[1])
    drop = int(sys.argv[2]) if len(sys.argv) > 2 else None
    nbad = 0
    for name, (J, I, forced) in cases.items():
        res = run(name, J, I, forced, drop)
        bad = [r for r in res if r[1] != 0]
        nbad += len(bad)
        print(name, "patterns", len(res), "vdims", sorted({r[2] for r in res}), "NOT finite:", bad, flush=True)
    if nbad:  # a projective test that fails is a failed conclusion, not a success (fix round 2, 2026-12-13)
        print("FAIL:", nbad, "patterns with a positive-dimensional quotient")
        sys.exit(1)
