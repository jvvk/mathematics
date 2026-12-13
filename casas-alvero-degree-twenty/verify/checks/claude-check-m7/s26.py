"""Check 26 (Claude, 2026-12-13): index 13 at 17, J = {12,13,15,16,17} (slots equal to c = 1), slot 18 small.
f = sum C(20,i) b_i x^i, b20 = 1, b19 = -1; f = x^17 N17 mod 17 with N17 = (x-1)((x-1)^2 - 3(y18-1)^2), so with y18
small the unit roots are near 1, 1 +- sqrt3, one each; the one near 1 is c = 1 itself.
E = f(1)/17 = sum_{i<=16} A_i b_i + 133 - 190 b18 (integral; f(1) = 0 since J is nonempty).
Step 1: labels at 7,8,9,10,11,14 in {0, 1, 1+sqrt3, 1-sqrt3} (1 forbidden at 10), y18 residue 0; keep E = 0 mod 17.
Step 2: on each survivor require b7 a unit (r = 7: every small nonzero root has valuation 1/10 and ratios reduce to
tenth roots of unity). Unit witnesses lift as a + (1-a) y18 + O(17) (root of N17). The linear form of E in y18 and
the other small witnesses must vanish at valuation 1/10: one nonzero coefficient forces that witness 0, two need
equal tenth powers. Step 3: all small witnesses 0; projective test (s17proj) with label-1 slots added to J and the
labels 1 +- sqrt3 as X1, X2."""
import json
import subprocess
import sys
from itertools import product
from math import comb

import flint

P = 17
A = {i: comb(20, i) // P for i in range(7, 17)}
J = {12, 13, 15, 16, 17}
SL = [7, 8, 9, 10, 11, 14]
F = flint.fq_default_ctx(P, 2)
g = F.gen()
PRF = flint.fq_default_poly_ctx(F)
r3 = PRF([F(-3), F(0), F(1)]).roots()[0][0]
LAB = {"0": F(0), "1": F(1), "1+s": 1 + r3, "1-s": 1 - r3}


def bvals(Y):
    """Y: slot -> field value (all slots 7..18). Returns b_7..b_20 over F (reduction mod 17)."""
    b = {20: F(1), 19: F(-1)}
    for k in range(18, 6, -1):
        b[k] = -sum((F(comb(20 - k, i - k)) * b[i] * Y[k] ** (i - k) for i in range(k + 1, 21)), F(0))
    return b


def Eres(Y):
    b = bvals(Y)
    return sum((F(A[i]) * b[i] for i in range(7, 17)), F(0)) + F(133) - F(190) * b[18]


def Y_of(lab, e=None, s=None):
    """Exact-at-residue point, with optional symbolic small values handled by the caller (dual numbers)."""
    Y = {k: F(1) for k in J}
    Y[18] = F(0)
    for k, l in zip(SL, lab):
        Y[k] = LAB[l]
    return Y


def lincoef(lab, var):
    """Coefficient of the small variable var (18 or a zero-labelled slot) in E, by a dual-number difference over
    F[eps]/(eps^2) emulated with two evaluations of a polynomial of degree <= 20 in eps: use exact derivative by
    finite differences over F_17^2 is unsafe, so differentiate the recursion directly."""
    # forward-mode derivative of the b recursion
    Y = Y_of(lab)
    dY = {k: F(0) for k in Y}
    if var == 18:
        dY[18] = F(1)
        for k, l in zip(SL, lab):
            if l in ("1+s", "1-s"):
                dY[k] = 1 - LAB[l]  # unit root of N17 moves as a + (1 - a) y18
    else:
        dY[var] = F(1)
    b = {20: F(1), 19: F(-1)}
    db = {20: F(0), 19: F(0)}
    for k in range(18, 6, -1):
        acc, dacc = F(0), F(0)
        for i in range(k + 1, 21):
            c = F(comb(20 - k, i - k))
            e = i - k
            acc += c * b[i] * Y[k] ** e
            dacc += c * (db[i] * Y[k] ** e + b[i] * F(e) * Y[k] ** (e - 1) * dY[k])
        b[k], db[k] = -acc, -dacc
    return sum((F(A[i]) * db[i] for i in range(7, 17)), F(0)) - F(190) * db[18], b


surv = []
for lab in product(LAB, repeat=len(SL)):
    if lab[SL.index(10)] == "1":
        continue
    if Eres(Y_of(lab)) == 0:
        surv.append(lab)
print("assignments with E = 0 mod 17:", len(surv))
patterns = []
stops = 0
for lab in surv:
    zeros = [k for k, l in zip(SL, lab) if l == "0"]
    c18, b = lincoef(lab, 18)
    cs = {k: lincoef(lab, k)[0] for k in zeros}
    b7unit = b[7] != 0
    coefs = [c18] + [cs[k] for k in zeros]
    ok = b7unit and all(c != 0 for c in coefs) and len({c**10 for c in coefs}) == len(coefs)
    print(dict(zip(SL, lab)), "b7 unit", b7unit, "zeros", zeros, "coef y18", c18, "others", cs,
          "-> all small witnesses 0" if ok else "-> NOT FORCED", flush=True)
    if not ok:
        print("STOP: step 2 fails here")
        stops += 1
        continue
    Jp = sorted(J | {k for k, l in zip(SL, lab) if l == "1"})
    forced = {str(k): ("X1" if l == "1+s" else "X2") for k, l in zip(SL, lab) if l in ("1+s", "1-s")}
    patterns.append((Jp, sorted(Jp + [int(k) for k in forced]), forced))
cases = {f"p{n}": [Jp, I, fo] for n, (Jp, I, fo) in enumerate(patterns)}
json.dump(cases, open("s26_patterns.json", "w"))
print("patterns for the projective test:", len(cases))
if stops:  # a failed step 2 is a failed conclusion (fix round 2, 2026-12-13)
    print("FAIL:", stops, "assignments where step 2 fails")
    sys.exit(1)
