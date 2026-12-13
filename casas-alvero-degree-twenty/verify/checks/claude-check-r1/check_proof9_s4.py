"""PROOF9 Section 4 (cases with r = 9, 10), Claude's own code on p9engine. 2026-12-12."""
FAILS: list = []  # outcome flags (referee fix round 2026-12-13)
from itertools import product
from p9engine import *
from p9_validate import CASES
H9 = [5] + [0] * 9 + [-5]                       # 5(1 - z^10)
H10 = [-55, 15] + [0] * 8 + [40]                # 15z - 55 + 40 z^10
d9, d10 = split_degree(H9), split_degree(H10)
print("splitting degrees r=9:", d9, " r=10:", d10)
Fd = Field(8)                                   # contains GF(19^2) and GF(19^8)
assert 8 % d9 == 0 and 8 % d10 == 0
R9 = [Fd.el(0)] + [x for x, e in Fd.roots(H9)]; R10 = [Fd.el(0)] + [x for x, e in Fd.roots(H10)]
assert len(R9) == 11 and len(R10) == 11 and all(e == 1 for x, e in Fd.roots(H9) + Fd.roots(H10))
print("both H have 10 distinct roots in GF(19^8)")
LIN = {}
for n, J in CASES.items():
    L = {}
    for i in range(9, 19):
        if i in J: continue
        c1 = E(Fd, 2, J, {i: Ser(Fd, 2, [Fd.el(0), Fd.el(1)])}).c[1]
        if c1 != 0: L[i] = c1
    LIN[n] = L
one, zero = Fd.el(1), Fd.el(0)
def sols(n, R, fixed):
    idx = sorted(LIN[n]); out = []
    for t in product(*[[fixed[i]] if i in fixed else R for i in idx]):
        z = dict(zip(idx, t))
        if 10 in z and z[10] == 0: continue
        if sum((LIN[n][i] * z[i] for i in idx), zero) == 0: out.append(tuple(z[i] for i in idx))
    return idx, out
def describe(n, idx, out):
    allzero = all(all(v == 0 for v in t) for t in out); allone = all(all(v == 1 for v in t) for t in out)
    return idx, len(out), "all-zero only" if allzero else "all-one only" if allone else "other"
for n in (3, 4, 25, 33, 11):
    idx, out = sols(n, R9, {})
    print("case", n, describe(n, idx, out))
    if n == 11:
        assert all(t[0] == t[1] and t[2] == -t[0] and t[0] != 0 for t in out), out
        print("   case 11: every solution is (a, a, -a), a != 0 :", len(out))
for n in (0, 1, 14, 28, 16):
    idx, out = sols(n, R10, {9: one})
    print("case", n, describe(n, idx, out))
    if n == 16:
        assert all(t[0] == 1 and t[3] == 1 and t[1] == t[2] for t in out); print("   case 16: (1, a, a, 1) only:", len(out))

T = lambda Fd, m, *c: Ser(Fd, m, [zero] + [Fd.el(x) if isinstance(x, int) else x for x in c])
# root equation with lambda eliminated via the root Z = 1 (q itself)
def Groot(J, Y, Zs, m):
    b = coeffs(Fd, m, J, Y); q = Ser(Fd, m, [zero, one])
    frac = (Ser.const(Fd, m, 20) - q * Zs) * (Ser.const(Fd, m, 20) - q).inv()
    return sum((A[i] * b[i] * q ** (i - 9) * (Zs ** (i - 9) - Zs ** 10 * frac) for i in range(9, 19)), Ser(Fd, m))

# case 11: q = y10 = y12, z18 = -1. Correction of Z18 from the root equation (r = 9)
J = CASES[11]; m = 4
def G11(eps):
    Z18 = Ser(Fd, m, [Fd.el(-1), Fd.el(eps)])
    Y = {10: T(Fd, m, 1), 12: T(Fd, m, 1), 18: Z18.shift(1)}
    return Groot(J, Y, Z18, m)
g0, g1 = G11(0), G11(1)
v = g0.val(); print("case 11 root eq valuation at eps=0:", v, " coefficients:", g0.c[:3], g1.c[:3])
k = next(i for i in range(m) if g0.c[i] != g1.c[i]); eps = -g0.c[k] / (g1.c[k] - g0.c[k])
print("case 11: Z18 = -1 + eps q with eps =", eps, " (Codex: 4)")
passed = []
for a, bb in product(R9, R9):
    Y = {10: T(Fd, 3, 1), 12: T(Fd, 3, 1), 18: T(Fd, 3, -1, eps), 15: T(Fd, 3, a), 17: T(Fd, 3, bb)}
    e = E(Fd, 3, J, Y)
    if e.c[1] == 0 and e.c[2] == 0: passed.append((a, bb))
print("case 11 degree-2 survivors:", passed); FAILS.append(bool(passed))

# case 16: y18 = y9 = q, y11 = y15 = a q, Y14 = b q
J = CASES[16]; passed = []
for a, bb in product(R10, R10):
    Y = {9: T(Fd, 3, 1), 18: T(Fd, 3, 1), 11: T(Fd, 3, a), 15: T(Fd, 3, a), 14: T(Fd, 3, bb)}
    e = E(Fd, 3, J, Y)
    if e.c[1] == 0 and e.c[2] == 0: passed.append((a, bb))
print("case 16 degree-2 survivors:", passed); FAILS.append(bool(passed))

# cases 0, 1: all-one tuples, Y17 = a q
surv = []
for n, base in ((0, (9, 18)), (1, (9, 11, 18))):
    for a in R10:
        Y = {i: T(Fd, 3, 1) for i in base}; Y[17] = T(Fd, 3, a)
        e = E(Fd, 3, CASES[n], Y)
        if e.c[1] == 0 and e.c[2] == 0: surv.append((n, a))
print("cases 0,1 degree-2 survivors:", surv); FAILS.append(surv != [(0, 13)])
# case 0, a = 13: correction of Z17, then degree-3 test with Y16 = a q
J = CASES[0]; m = 4
def G0(eps):
    Z17 = Ser(Fd, m, [Fd.el(13), Fd.el(eps)])
    Y = {9: T(Fd, m, 1), 18: T(Fd, m, 1), 17: Z17.shift(1)}
    return Groot(J, Y, Z17, m)
g0, g1 = G0(0), G0(1)
k = next(i for i in range(m) if g0.c[i] != g1.c[i]); assert all(g0.c[i] == 0 for i in range(k))
eps0 = -g0.c[k] / (g1.c[k] - g0.c[k]); print("case 0: Z17 = 13 + eps q with eps =", eps0, " (Codex: 7); first nonzero order", k)
passed = []
for a in R10:
    Y = {9: T(Fd, 4, 1), 18: T(Fd, 4, 1), 17: T(Fd, 4, 13, eps0), 16: T(Fd, 4, a)}
    e = E(Fd, 4, J, Y)
    if all(e.c[i] == 0 for i in range(4)): passed.append(a)
print("case 0 degree-3 survivors:", passed); FAILS.append(bool(passed))
import sys
print("PASS" if len(FAILS) == 4 and not any(FAILS) else f"FAIL {FAILS}"); sys.exit(0 if len(FAILS) == 4 and not any(FAILS) else 1)
