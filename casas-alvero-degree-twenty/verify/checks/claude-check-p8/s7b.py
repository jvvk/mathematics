"""PROOF8 Section 7, d = t: low equations + G0(s) = G0(3s) = 0 at 19, r = 12, per pivot. Claude 2026-12-12."""
from math import comb
import subprocess, sys, sympy as sp
A19 = {i: comb(20, i) // 19 for i in range(8, 19)}
X = {i: sp.Symbol(f"x{i}") for i in range(8, 12)}; zs, w, s, T = sp.symbols("z w s T")
def low(j, Dzero):
    xs = {i: (sp.Integer(0) if i < j else sp.Integer(1) if i == j else X[i]) for i in range(8, 12)}
    a = {12: sp.Integer(1)}
    for k in range(11, 7, -1): a[k] = sp.expand(-sum(comb(20 - k, i - k) * a[i] * xs[k] ** (i - k) for i in range(k + 1, 13)))
    h = sp.expand(sum(A19[i] * a[i] * zs ** (i - 8) for i in range(8, 13)))
    D = sp.expand(h.subs(zs, 1)); H = sp.expand(h - (0 if Dzero else D) * zs ** 11)
    eqs = [sp.expand(xs[i] * H.subs(zs, xs[i])) for i in range(j + 1, 12)]
    if j > 8: eqs.append(a[9])
    eqs.append(D if Dzero else sp.expand(w * D - 1))
    return xs, eqs, H, D, a
def G0eqs(xs, H):
    P = sp.expand(zs * H); x11 = xs[11]
    G0 = sp.expand(sp.cancel((P.subs(zs, x11 + zs) - P.subs(zs, x11)) / zs))
    return [sp.expand(G0.subs(zs, s)), sp.expand(G0.subs(zs, 3 * s))]
def sing(vs, eqs, tail):
    src = ("ring R = 19,(" + ",".join(map(str, vs)) + "),dp; option(redSB); ideal I = " +
           ",".join(str(e).replace("**", "^") for e in eqs) + "; ideal G = std(I); " + tail + " quit;")
    return subprocess.run(["Singular", "-q"], input=src, capture_output=True, text=True, timeout=1500).stdout.strip()
if __name__ == "__main__":
    res = {}
    for j in (11, 10, 9):  # pivot 8 (Singular did not finish in 1500 s) is s7c.py (msolve) + s7d.py
        xs, eqs, H, D, a = low(j, False)
        eqs += G0eqs(xs, H)
        vs = [X[i] for i in range(j + 1, 12)] + [s, w]
        tail = "print(vdim(G)); print(size(G)); "
        if j <= 10: tail += "int N; for(N=1;N<=40;N++){ if(reduce(x11^N,G)==0){print(\"x11^N in I, N=\"); print(N); break;} } "
        res[j] = sing(vs, eqs, tail)
        print("pivot", j, ":", res[j]); sys.stdout.flush()
    ok = res[11].split()[:2] == ["0", "1"] and res[9].split()[:2] == ["0", "1"] and "x11^N in I, N=\n3" in res[10]
    print("PASS" if ok else "FAIL: pivots 11, 9 unit ideal and x11^3 in I at pivot 10 expected")
    sys.exit(0 if ok else 1)
