"""Recompute the formulas and constants of the paper. Written from the text alone; it shares nothing with the Lean files.

Needs sympy. Every check is exact (symbolic or rational). Run: python3 -I check_paper.py
"""
import itertools
import random
import sys
from fractions import Fraction as Fr

import sympy as sp

if not __debug__:
    sys.exit("do not run with -O")
random.seed(7)


def rnd(lo: int = -9, hi: int = 9, nonzero: bool = True) -> sp.Rational:
    while True:
        r = sp.Rational(random.randint(lo, hi), random.randint(1, 7))
        if r or not nonzero:
            return r


def k(x):
    return 1 / abs(x) ** 3


# --- introduction: the five-body example -------------------------------------------------------
pos = [-2, -1, 0, 1, 2]
mass = [Fr(21, 16), Fr(21, 16), Fr(353, 192), Fr(21, 16), Fr(21, 16)]
for i in range(5):
    f = sum(mass[j] * (pos[j] - pos[i]) / Fr(abs(pos[j] - pos[i]) ** 3) for j in range(5) if j != i)
    assert f == -pos[i]
assert sum(m * x for m, x in zip(mass, pos)) == 0
assert Fr(21, 16) * (1 - Fr(1, 4) - Fr(1, 9)) - Fr(353, 192) == -1
assert -Fr(21, 16) * (1 + Fr(1, 9) + Fr(1, 16)) - Fr(1, 4) * Fr(353, 192) == -2
print("example: ok")

# --- (3.1): derivatives of the force d/|d|^3 along a curve through a real point ------------------
t = sp.symbols("t", real=True)
x, a1, b1, f1 = sp.symbols("x a1 b1 f1", real=True)
for sign in (1, -1):
    X0 = sign * sp.symbols("X0", positive=True)
    re = X0 + a1 * t + f1 * t**2 / 2
    im = b1 * t
    r2 = re**2 + im**2
    fx, fy = re * r2 ** sp.Rational(-3, 2), im * r2 ** sp.Rational(-3, 2)
    K = 1 / (sign * X0) ** 3
    d1 = [sp.simplify(sp.diff(g, t).subs(t, 0)) for g in (fx, fy)]
    d2 = [sp.simplify(sp.diff(g, t, 2).subs(t, 0)) for g in (fx, fy)]
    assert sp.simplify(d1[0] + 2 * a1 * K) == 0 and sp.simplify(d1[1] - b1 * K) == 0
    assert sp.simplify(d2[0] - (-2 * f1 + (6 * a1**2 - 3 * b1**2) / X0) * K) == 0
    assert sp.simplify(d2[1] + 6 * a1 * b1 / X0 * K) == 0
print("third and fourth derivatives: ok")

# --- (3.2): four derivatives of the area ---------------------------------------------------------
v = sp.symbols("Xj aj bj Fj Pj Tj Rj Sj Xl al bl Fl Pl Tl Rl Sl", real=True)
c = [sp.Integer(1), t, t**2 / 2, t**3 / 6, t**4 / 24]


def curve(X, a, b, F, P, T, R, S):
    return X + a * t + F * c[2] + P * c[3] + R * c[4], b * t + T * c[3] + S * c[4]


jr, ji = curve(*v[:8])
lr, li = curve(*v[8:])
area = sp.expand(jr * li - ji * lr)
Xj, aj, bj, Fj, Pj, Tj, Rj, Sj, Xl, al, bl, Fl, Pl, Tl, Rl, Sl = v


def br(f, g, F_, G_):  # [f,g] with f_i = g_i = 0
    return f * G_ - g * F_


want = [
    br(Xj, bj, Xl, bl),
    2 * br(aj, bj, al, bl),
    br(Xj, Tj, Xl, Tl) + 3 * br(Fj, bj, Fl, bl),
    br(Xj, Sj, Xl, Sl) + 4 * br(Pj, bj, Pl, bl) + 4 * br(aj, Tj, al, Tl),
]
for n, w_ in enumerate(want, 1):
    assert sp.expand(sp.diff(area, t, n).subs(t, 0) - w_) == 0
print("derivatives of the area: ok")

# --- (3.6)-(3.7): splitting off the exceptional body and elimination ---------------------------------
for _ in range(6):
    n = random.choice([5, 6, 7])
    X = []
    while len(set(X)) < n:
        X = [rnd(-9, 9, False) for _ in range(n)]
    m = [rnd(1, 9) for _ in range(n)]
    w, d, cc, b = (rnd() for _ in range(4))
    al_ = [sp.Integer(0)] + [cc * (X[i] - X[0]) + b for i in range(1, n)]
    be_ = [sp.Integer(0)] + [w * (X[i] - X[0]) + d for i in range(1, n)]
    for i in range(1, n):
        def s(h):
            return sum(m[j] * h(j) * k(X[j] - X[i]) for j in range(n) if j != i)
        F = s(lambda j: X[j] - X[i])
        P = -2 * s(lambda j: al_[j] - al_[i])
        T = s(lambda j: be_[j] - be_[i])
        S = -6 * s(lambda j: (al_[j] - al_[i]) * (be_[j] - be_[i]) / (X[j] - X[i]))
        xi = X[i] - X[0]
        ki = k(xi)
        assert T == w * F - m[0] * d * ki
        assert P == -2 * cc * F + 2 * m[0] * b * ki
        assert S == -6 * cc * w * F + 6 * m[0] * (cc * d + b * w + b * d / xi) * ki
        rel1 = T - 3 * w * F
        rel2 = S + 4 * cc * T - 4 * w * P
        assert rel2 + 3 * cc * rel1 == m[0] * (6 * b * d / xi - (cc * d + 2 * w * b)) * ki
print("crossing relation: ok")

# --- Lemma 3.5 and the figure ----------------------------------------------------------------------
p, q, r, A, B, kap, u = sp.symbols("p q r A B kappa u")
sol = sp.solve([y**5 - kap * y**4 - A * y - B for y in (p, q, r)], [kap, A, B], dict=True)[0]
h2 = p**2 + q**2 + r**2 + p * q + p * r + q * r
assert sp.simplify(sol[B] * h2 - p * q * r * ((p * q) ** 2 + (p * r) ** 2 + (q * r) ** 2 + p * q * r * (p + q + r))) == 0
assert sp.expand(sp.diff(u**5 - kap * u**4, u, 2) - 4 * u**2 * (5 * u - 3 * kap)) == 0
fig = [Fr(-6, 100), Fr(-2, 1000)]


def g(y):  # left side minus right side for kappa = 1
    y = Fr(y)
    return abs(y) ** 3 * y * (y - 1) - fig[0] * y - fig[1]


drawn = [Fr(-34295, 100000), Fr(-3335, 100000), Fr(50582, 100000), Fr(92021, 100000)]
for y in drawn:
    e = Fr(1, 10000)
    assert g(y - e) * g(y + e) < 0, float(y)
print("count and Figure 2: ok")

# --- Lemma 4.1 ---------------------------------------------------------------------------------------
assert 4 * Fr(3, 10) ** 3 > Fr(27, 256) and Fr(43, 100) ** 3 + Fr(43, 100) ** 4 > Fr(27, 256)
y = sp.symbols("y")
for poly, bound in ((y**3 * (1 - y), sp.Rational(27, 256)), (y**3 * (4 - 5 * y), sp.Rational(27, 125))):
    pts = [z for z in sp.solve(sp.diff(poly, y), y)] + [0, 1]
    assert max(poly.subs(y, z) for z in pts) == bound


def h(n, *z):
    return sum(sp.prod(mon) for mon in itertools.combinations_with_replacement(z, n))


assert sp.expand(h(3, p, q, r) - r * h(2, p, q, r) - h(3, p, q)) == 0
assert sp.expand(h(3, p, q, r) - p * h(2, p, q, r) - h(3, q, r)) == 0
line3 = sp.expand((p - q) * (p - r) * (q - r) * (h(3, p, q, r) - kap * h(2, p, q, r)))
f = lambda z: z**5 - kap * z**4
assert sp.expand(line3 - ((q - r) * f(p) - (p - r) * f(q) + (p - q) * f(r))) == 0
assert Fr(27, 125) * Fr(4, 3) == Fr(36, 125) and Fr(2, 3) * (Fr(16, 81) + Fr(8, 27)) == Fr(80, 243) > Fr(36, 125)
print("bounds for four points: ok")

# --- Section 4: identities for five bodies, tested on random exact data -----------------------------
# Data satisfying only the linear relations (no dynamics needed): centred X, alpha and beta of the stated form.
b, d, kap, tau, U, I, V, W, J, Om, N, G = sp.symbols("b d kappa tau U I V W J Omega N G")
w = d * kap * (6 + tau) / 2
cc = -b * kap * tau
assert sp.expand(6 * b * d * kap - (cc * d + 2 * w * b)) == 0
assert sp.expand(w + d * kap * tau - sp.Rational(3, 2) * d * kap * (2 + tau)) == 0
UI = (b**2 + d**2) * kap**2 * W + Om**2
Nval = U * (Om**2 + d**2 * kap**2 * V - 2 * b**2 * kap**2 * V)
Gval = U * kap**2 * ((d**2 - 2 * b**2) * V - (b**2 + d**2) * W)
assert sp.expand(Nval - U * UI - Gval) == 0
third = -48 * b * kap * Gval - U * (6 * b**3 * kap**3 * J - 9 * b * kap * (2 * Om * d * kap * V + d**2 * kap**2 * J))
third = third.subs(Om, sp.Rational(3, 2) * d * kap * (2 + tau))
final = d**2 * ((2 + 9 * tau) * V + 3 * J + 16 * W) + b**2 * (32 * V + 16 * W - 2 * J)
assert sp.expand(third - 3 * U * b * kap**3 * final) == 0
# Lemma 4.3
sFe, C1, C2 = sp.symbols("sFe C1 C2")
s1 = sp.solve([d * sFe - 2 * w * N + U * (C1 - cc * C2 / b), cc * d * U / b + 2 * w * U - I * (C1 - cc * C2 / b)], [sFe, C1], dict=True)[0]
assert sp.simplify(-2 * (cc * N + b * s1[sFe]) + 12 * b * kap * (N - U**2 / I)) == 0
# pair sums
for _ in range(4):
    n = 5
    X = []
    while len(set(X)) < n:
        X = [rnd(-9, 9, False) for _ in range(n)]
    m = [rnd(1, 9) for _ in range(n)]
    M = sum(m)
    mean = sum(mi * xi for mi, xi in zip(m, X)) / M
    X = [xi - mean for xi in X]
    bb, dd, kk, tt = (rnd() for _ in range(4))
    OO = sp.Rational(3, 2) * dd * kk * (2 + tt)
    ww, c0 = dd * kk * (6 + tt) / 2, -bb * kk * tt
    e = [0] + [1] * (n - 1)
    al_ = [c0 * X[i] + bb * e[i] for i in range(n)]
    be_ = [ww * X[i] + dd * e[i] for i in range(n)]
    pairs = list(itertools.combinations(range(n), 2))
    F = [sum(m[j] * (X[j] - X[i]) * k(X[j] - X[i]) for j in range(n) if j != i) for i in range(n)]
    P = [-2 * sum(m[j] * (al_[j] - al_[i]) * k(X[j] - X[i]) for j in range(n) if j != i) for i in range(n)]
    T = [sum(m[j] * (be_[j] - be_[i]) * k(X[j] - X[i]) for j in range(n) if j != i) for i in range(n)]
    S = [-6 * sum(m[j] * (al_[j] - al_[i]) * (be_[j] - be_[i]) / (X[j] - X[i]) * k(X[j] - X[i]) for j in range(n) if j != i) for i in range(n)]
    R = [sum(m[j] * (-2 * (F[j] - F[i]) + (6 * (al_[j] - al_[i]) ** 2 - 3 * (be_[j] - be_[i]) ** 2) / (X[j] - X[i])) * k(X[j] - X[i]) for j in range(n) if j != i) for i in range(n)]
    Ue = sum(m[i] * m[j] / abs(X[i] - X[j]) for i, j in pairs)
    Ie = sum(mi * xi**2 for mi, xi in zip(m, X))
    assert sum(m[i] * m[j] * (X[i] - X[j]) ** 2 for i, j in pairs) == M * Ie
    Y = {(i, j): sp.Rational(e[j] - e[i]) / (kk * (X[j] - X[i])) for i, j in pairs}
    Pw = {(i, j): m[i] * m[j] * (X[j] - X[i]) ** 2 / (M * Ie) for i, j in pairs}
    Qw = {(i, j): m[i] * m[j] / (Ue * abs(X[j] - X[i])) for i, j in pairs}
    assert sum(Pw.values()) == 1 and sum(Qw.values()) == 1
    EP = lambda fn: sum(Pw[z] * fn(Y[z] - tt) for z in pairs)
    EQ = lambda fn: sum(Qw[z] * fn(Y[z] - tt) for z in pairs)
    for i, j in pairs:
        dX = X[j] - X[i]
        assert al_[j] - al_[i] == bb * kk * (Y[i, j] - tt) * dX
        assert be_[j] - be_[i] == (OO + dd * kk * (Y[i, j] - tt)) * dX
        if Y[i, j]:
            assert Ue / (M * Ie * abs(kk) ** 3) * Qw[i, j] == Pw[i, j] * abs(Y[i, j]) ** 3
    one, sq, cu = (lambda z: z), (lambda z: z**2), (lambda z: z**3)
    mv = sum(m[i] * al_[i] for i in range(n)), sum(m[i] * be_[i] for i in range(n))
    ctr = sum(m[i] * (al_[i] ** 2 + be_[i] ** 2) for i in range(n)) - (mv[0] ** 2 + mv[1] ** 2) / M
    # the paper has mean zero for Y - tau; here the first moments are kept, so the general formulas are tested
    assert ctr == Ie * ((bb**2 + dd**2) * kk**2 * EP(sq) + OO**2 + 2 * OO * dd * kk * EP(one))
    lhs = sum(m[i] * (al_[i] * P[i] + be_[i] * T[i]) for i in range(n))
    assert lhs == Ue * (2 * bb**2 * kk**2 * EQ(sq) - OO**2 - dd**2 * kk**2 * EQ(sq) - 2 * OO * dd * kk * EQ(one))
    FP = sum(m[i] * F[i] * P[i] for i in range(n))
    lhs = sum(m[i] * (al_[i] * R[i] + be_[i] * S[i]) for i in range(n)) + 3 * FP
    cub = sum(m[i] * m[j] * k(X[j] - X[i]) * (6 * (al_[j] - al_[i]) ** 3 - 9 * (al_[j] - al_[i]) * (be_[j] - be_[i]) ** 2) / (X[j] - X[i]) for i, j in pairs)
    assert lhs == 4 * FP - cub
    assert cub == Ue * (6 * bb**3 * kk**3 * EQ(cu) - 9 * bb * kk * (OO**2 * EQ(one) + 2 * OO * dd * kk * EQ(sq) + dd**2 * kk**2 * EQ(cu)))
    eps = [sum(m[j] * (e[j] - e[i]) * k(X[j] - X[i]) for j in range(n) if j != i) for i in range(n)]
    assert all(T[i] == ww * F[i] + dd * eps[i] and P[i] == -2 * (c0 * F[i] + bb * eps[i]) for i in range(n))
    assert sum(m[i] * X[i] * eps[i] for i in range(n)) == sum(m[i] * e[i] * F[i] for i in range(n))
    assert sum(m[i] * X[i] * F[i] for i in range(n)) == -Ue
print("five-body identities: ok")

# --- Lemma 4.4 -------------------------------------------------------------------------------------
assert 4 * Fr(16, 10) > Fr(187, 100) ** 2 and 2 - Fr(387, 100) == -Fr(187, 100)  # 2 sqrt(1.6) > 1.87
assert Fr(48, 30) == Fr(16, 10) and 3 * Fr(43, 100) + 6 * Fr(43, 100) == Fr(387, 100)
s_ = sp.symbols("s", positive=True)
assert sp.solve(36 * s_**2 - 4 * 48 * s_, s_) == [sp.Rational(16, 3)]
z = sp.symbols("z", positive=True)
cubic = sp.Rational(71, 100) - sp.Rational(258, 100) * z + 16 * z**3
zmin = sp.solve(sp.diff(cubic, z), z)[0]
assert cubic.subs(z, zmin) > sp.Rational(3, 10)
print("moment inequality constants: ok")

# --- Section 5: determinant identity ------------------------------------------------------------------
la, mu, p_, q_, dp, dq, dl, dm, nn = sp.symbols("la mu p q dp dq dl dm nn")
# coordinates in the orthogonal basis nu, nu', E; |nu'|^2 = nn
ip = lambda x, y: x[0] * y[0] + nn * x[1] * y[1] + x[2] * y[2]
Z, Wl = (la, 0, la * p_), (mu, 0, mu * q_)
dZ, dW = (dl, la, dl * p_ + la * dp), (dm, mu, dm * q_ + mu * dq)
assert sp.expand(ip(Z, Wl) * ip(dZ, dW) - ip(dZ, Wl) * ip(Z, dW) - (la * mu) ** 2 * ((1 + p_ * q_) * nn + dp * dq)) == 0
print("determinant identity: ok")
print("all checks passed")
