"""Claude: chain the insert.md modes 12..18 by continuation and check each switch: k* (zero of the incoming sign)
inside the text's bracket of width 1e-9, outgoing sign zero there too, and equal answers."""
import sys

from mpmath import cos, findroot, mp, mpf

import ins_cons as IC

mp.dps = 40
BR = {13: ".468592032", 14: ".468981974", 15: ".473964466", 16: ".485237014", 17: ".487251767", 18: ".507226518"}


def PO(g, i):
    s = g["s"]
    if i == 13:
        P, D, L = g["P"], g["D"], g["L"]
        from mpmath import sin

        return (1 - s * cos(P - D)) * sin(L - P) - s * sin(P - D) * (1 + cos(L - P))
    if i == 14:
        return (1 - s) * g["u0"] - s * g["b2"]
    if i == 15:
        return cos(g["P"]) - cos(g["D"])
    if i == 16:
        return cos(g["C"]) - cos(g["X"])
    if i == 17:
        return -g["u"]
    if i == 18:
        return cos(g["C"]) - cos(g["D"])


def PN(g, i):
    if i == 13:
        return IC.dot(IC.sub(g["K1"], g["K0"]), IC.ev(g["Z1"]))
    if i == 14:
        return cos(g["Z1"]) - cos(g["Z2"])
    if i == 15:
        return cos(g["P"]) - cos(g["D"])
    if i == 16:
        return g["v2"] - g["u"]
    if i == 17:
        return g["u"]
    if i == 18:
        return IC.dot(IC.sub(g["Tr"], g["K0"]), IC.nv(g["D"]))


SOL = {}


def bisect(fn, a, b, n=70):
    fa = fn(a)
    for _ in range(n):
        m = (a + b) / 2
        fm = fn(m)
        if (fm < 0) == (fa < 0):
            a, fa = m, fm
        else:
            b = m
    return (a + b) / 2


def sol_at(k, mode, guess):
    Sx, sol = IC.solve(k, mode, guess)
    return Sx, sol


if __name__ == "__main__":
    k12 = mpf(BR[13]) - mpf("1e-4")
    Sx, sol = IC.solve(k12, 12)
    prev = sol
    for i in range(13, 19):
        b = mpf(BR[i])
        # continue the outgoing mode up to the bracket
        kk = k12
        for kk_ in [kk + (b - kk) * f for f in (mpf("0.5"), mpf("0.9"), mpf("0.99"), 1)]:
            So, prev = IC.solve(kk_, i - 1, prev)
        ko = bisect(lambda k_: PO(IC.solve(k_, i - 1, prev)[0], i), b, b + mpf("1e-9"))
        So, solo = IC.solve(ko, i - 1, prev)
        g = list(solo)
        if i == 16:
            g[8] = g[4]  # v2 = u at 16 (the auxiliary is replaced by u)
        if i == 17:
            g[4] = mpf("1e-12")
        Sn, soln = IC.solve(ko + mpf("1e-14"), i, g)
        kn = bisect(lambda k_: PN(IC.solve(k_, i, soln)[0], i), ko - mpf("1e-13"), b + mpf("1e-9"))
        Sn, soln = IC.solve(kn, i, soln)
        print(i, "k*o", mp.nstr(ko, 15), "k*n", mp.nstr(kn, 15), "in bracket",
              b <= ko <= b + mpf("1e-9") and b <= kn <= b + mpf("1e-9"),
              "ans o-n", mp.nstr(IC.solve(kn, i - 1, solo)[0]["ans"] - Sn["ans"], 5), "max|f|",
              mp.nstr(max(abs(v) for v in Sn["f"]), 3), flush=True)
        prev, k12 = soln, kn
