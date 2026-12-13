"""Low systems at 17 for multiplicity 7 (Claude 2026-12-13), NOTE_CORE (4) with p = 17: pivot j (x_i = 0 below j,
x_j = 1), a_r = 1, a_k = -sum C(20-k,i-k) a_i x_k^(i-k), h = sum_{i=7}^r A_i a_i z^(i-7), D = h(1),
H = h - D z^10 (d = t, D != 0) or H = h (D = 0, d > t). Labels x_i (j < i < r): x_i H(x_i) = 0.
For j > 7: (A8 - 13 A7) a8 = 0 with A8 - 13 A7 = 14 mod 17, so a8 = 0 (H'(0) = 0).
Inner endpoint e (8 <= e < r): the block [7, e) rescaled at its own minimum with b_e as top and D' = 0:
pivot j' < e, labels x_i (j' < i < e), h' = sum_{i<=e} A_i a'_i z^(i-7), h'(1) = 0, x_i h'(x_i) = 0, a'_8 = 0 if j' > 7.
Usage: python3 low17.py <r> -> standard bases (vdim, basis) over F17."""
import subprocess
import sys
from math import comb

import sympy as sp

P, m = 17, 7
A = {i: comb(20, i) // P for i in range(m, 17)}
z = sp.Symbol("z")
X = {i: sp.Symbol(f"x{i}") for i in range(m, 17)}


def hpoly(r, xs):
    a = {r: sp.Integer(1)}
    for k in range(r - 1, m - 1, -1):
        a[k] = sp.expand(-sum(comb(20 - k, i - k) * a[i] * xs[k] ** (i - k) for i in range(k + 1, r + 1)))
    h = sp.expand(sum(A[i] * a[i] * z ** (i - m) for i in range(m, r + 1)))
    return h, sp.expand(h.subs(z, 1)), a


def sing(eqs, vars_):
    if not vars_:
        return "novars " + str([sp.expand(e) % P for e in eqs])
    src = (f"option(redSB); ring R = 17,({','.join(vars_)}),dp; ideal I = " + ",".join(str(sp.expand(e)).replace("**", "^") for e in eqs)
           + "; ideal G = std(I); int v = vdim(G); print(v); if (v >= 0 && v <= 40) {"
           + f" ring S = 17,({','.join(vars_)}),lp; ideal L = fglm(R, G); print(L);" + "} quit;")
    out = subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=1500).stdout
    return " ".join(out.split())


def system(r, j, Dzero, extra=()):
    xs = {i: (sp.Integer(0) if i < j else sp.Integer(1) if i == j else X[i]) for i in range(m, r)}
    h, D, a = hpoly(r, xs)
    H = h if Dzero else sp.expand(h - D * z**10)
    eqs = [sp.expand(X[i] * H.subs(z, X[i])) for i in range(j + 1, r)]
    vars_ = [f"x{i}" for i in range(j + 1, r)]
    if Dzero:
        eqs.append(D)
    else:
        eqs.append(sp.expand(sp.Symbol("w") * D - 1)); vars_.append("w")
    if j > m:
        eqs.append(a[m + 1])
    eqs += list(extra)
    return eqs, vars_, H, D, a


if __name__ == "__main__":
    r = int(sys.argv[1])
    print("A8 - 13 A7 mod 17 =", (A[8] - 13 * A[7]) % P)
    for e in range(8, r):
        for j in range(m, e):
            eqs, vars_, H, D, a = system(e, j, True)
            print(f"inner endpoint {e} pivot {j} (D'=0): {sing(eqs, vars_)[:300]}", flush=True)
    for j in range(m, r):
        for Dzero in (False, True):
            eqs, vars_, H, D, a = system(r, j, Dzero)
            print(f"r={r} pivot {j} {'D=0' if Dzero else 'D!=0'}: a_j = {a[j] if j > m else '-'} :: {sing(eqs, vars_)[:400]}", flush=True)
