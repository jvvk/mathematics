#!/usr/bin/env python3
"""Numerical checks of the modular-forms steps in Sections 2 to 4 and 6 of the paper (written by Claude).
H1 eta-criterion sums, weights, characters.  H2 exact orders and p-valuations at every cusp class.
H3 numerical weight/character of F, g, f, e_{r,i} under random Gamma_0 matrices (130 / 200 digits), with
the wrong-weight basis e/B as a negative control.  H4 behaviour of T, X, Z at z -> -1/z and y at -1/(pz).
H5 arithmetic inequalities used in Sections 5 and 6."""
import random, sys
if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")
from fractions import Fraction as Q
from math import gcd, isqrt
from mpmath import mp, mpf, mpc, exp, pi, sqrt
# Usage: modularity_checks.py <13|7> [digits]. f is sampled near the real axis and loses 80-100 digits to
# cancellation, so low precision gives a FALSE failure of the f check (seen at 40, 60, 80, 90 digits).
if len(sys.argv) < 2 or sys.argv[1] not in ("13", "7"): raise SystemExit("usage: modularity_checks.py <13|7> [digits]")
mp.dps = int(sys.argv[2]) if len(sys.argv) > 2 else {"13": 130, "7": 200}[sys.argv[1]]
EPS = mpf(10) ** -(mp.dps - 2)
R = {13: (2, 6, 1, 3, {1: -2, 2: 2, 4: -1}), 7: (8, 3, 2, 12, {1: -2, 2: 1, 4: 1, 8: -1})}
TOL = mpf(10) ** -22
def ok(name, cond):
    print(("PASS " if cond else "FAIL ") + name)
    if not cond: raise SystemExit(1)
def sums(s, M): return sum(t*e for t, e in s.items()), sum(Q(M, t)*e for t, e in s.items())
def order(s, c): return sum(Q(gcd(c, t)**2 * e, 24*t) for t, e in s.items())
def val(s, c, p):  # valuation of prod (gcd(c,t)/t)^{s_t/2}
    v = lambda n: 1 if n % p == 0 else 0
    return sum(Q(e*(v(gcd(c, t)) - v(t)), 2) for t, e in s.items())
def step(s, c): return min(Q(gcd(c, t)**2, t) for t, e in s.items() if e)
def eta(z):
    q = exp(2j*pi*z); r = mpc(0); n = 0
    while True:
        t = q**(n*(3*n-1)//2) + (q**(n*(3*n+1)//2) if n else 0)
        r += (-1)**n * t; n += 1
        if abs(t) < EPS: return exp(2j*pi*z/24)*r
def etaq(s, z):
    r = mpc(1)
    for t, e in s.items(): r *= eta(t*z)**e
    return r
def theta(z):
    q = exp(2j*pi*z); r = mpc(1); n = 1
    while abs(q)**(n*n) > EPS: r += 2*q**(n*n); n += 1
    return r
def E2(z):
    q = exp(2j*pi*z); r = mpc(1); n = 1
    while abs(q)**n > EPS: r -= 24*n*q**n/(1-q**n); n += 1
    return r
T = lambda z: 2*E2(2*z) - E2(z)
def H(p, i, z):
    if p == 13:
        return etaq({1: 8, 2: 8}, z)*T(z)**(5-2*i)*etaq({2: 16, 1: -8}, z)**i
    X, Z = theta(z)**2, theta(2*z)**2
    return X*Z*(X-Z)*(X-2*Z)*X**(11-i)*(X-Z)**i
def leg(d, p): return 1 if pow(d, (p-1)//2, p) == 1 else -1
def chi(d, p): return leg(d, p)*(1 if p == 13 or d % 4 == 1 else -1)
def gammas(M, k):
    out = []
    while len(out) < k:
        c = M*random.choice([1, -1, 2, 3]); e = random.randrange(-60, 60)
        if gcd(c, e) == 1:
            u = pow(e, -1, abs(c)); out.append((u, (u*e-1)//c, c, e))
    return out
random.seed(1)
for p, (N, b, a, d, r) in R.items():
    if len(sys.argv) > 1 and int(sys.argv[1]) != p: continue
    print("== p =", p)
    F = {**r, **{p*t: -e for t, e in r.items()}}; B = {1: -p, p: 1}; y = {p: 2*a, 1: -2*a}
    ok(f"H1 F sums {sums(F, 4*N*p)}, sum r = -1", all(x % 24 == 0 for x in sums(F, 4*N*p)) and sum(r.values()) == -1)
    ok(f"H1 B sums {sums(B, p)}, y sums {sums(y, p)}", all(x % 24 == 0 for x in sums(B, p)+sums(y, p)))
    for c in range(1, 4*N*p+1):
        good = c % p == 0
        assert val(F, c, p) == (0 if good else Q(-1, 2)) == val(B, c, p)
        assert val(y, c, p) == (0 if good else -a)
        if good:
            assert order(B, c) == 0
            o = order(F, c); assert o > 0 or -o < step(F, c)
            # constant term absent: 0 is not o + multiple of step
            assert (o/step(F, c)).denominator > 1 or o > 0
    print("PASS H2 F, B, y valuations and orders at every denominator c <=", 4*N*p)
    for c in range(p, N*p*2+1, p):   # good cusps of g: all numerators, all j
        w = N//gcd(N, c*c)
        for u in range(1, 4*c, max(1, c//7)):
            if gcd(u, c) > 1: continue
            for j in range(4):
                D = gcd(u+j*c, 4); assert w*Q(D*D, 4)*order(F, 4*c//D) >= -1
    print("PASS H2 g has at most simple poles at good cusps")
    Fz = lambda z: etaq(F, z)
    g = lambda z: sum(Fz((z+j)/4) for j in range(4))/4
    f = lambda z: sum(g((z+j)/p) for j in range(p))/p
    def e(rr, i, z, off=1): return etaq(B, z)**(off+2*a*rr)*etaq({1: 24}, z)**(rr-1)*H(p, i, z)
    def inv(fn, M, k):
        worst = mpf(0)
        for (u, v, c, ee) in gammas(M, k):
            z = mpc(-mpf(ee)/c, mpf(1)/abs(c)) + mpc('0.13', '0.21')/abs(c)
            A, C = fn(z), fn((u*z+v)/(c*z+ee)); worst = max(worst, abs(C-chi(ee % (4*p), p)*A)/abs(A))
        return worst
    ok("H3 F weight 0, char chi, level 4Np", inv(Fz, 4*N*p, 6) < TOL)
    ok("H3 g weight 0, char chi, level Np", inv(g, N*p, 6) < TOL)
    df = inv(f, N*p, 4); print("     f discrepancy", mp.nstr(df, 3), "at", mp.dps, "digits")
    ok("H3 f weight 0, char chi, level Np", df < TOL)
    ok("H3 e_{r,i} weight 0, char chi, level Np", all(inv(lambda z: e(rr, i, z), N*p, 4) < TOL for rr in (1, 2, 3) for i in range(d)))
    ok("H3 control: e/B is NOT weight 0", inv(lambda z: e(1, 0, z, 0), N*p, 4) > mpf(10)**-3)
    z = mpc('0.17', '0.9')
    ok("H4 y(-1/(pz)) = p^-a / y(z)", abs(etaq(y, -1/(p*z))*etaq(y, z)*p**a - 1) < TOL)
    ok("H4 y = Delta B^{2a}", abs(etaq({1: 24}, z)*etaq(B, z)**(2*a)/etaq(y, z)-1) < TOL)
    w = lambda n: n//2
    ok("H5 inequalities", all(a*(t-1) >= (t+1)//2 for t in range(2, 500)) and all(w(s+t)-w(s) <= (t+1)//2 for s in range(1, 60) for t in range(1, 60))
       and all(s-rr-1+w(rr) >= 1+w(s) for rr in range(1, 60) for s in range(rr+4, 200)) and all(1+w(s)-w(rr) <= 3 for rr in range(1, 60) for s in range(1, rr+4))
       and all(w(n)-w(n-p) >= 3 for n in range(p+1, 200)))
z = mpc('0.17', '0.9')
ok("H4 T|S", abs(T(-1/z)/z**2 - (E2(z/2)/2-E2(z))) < TOL)
ok("H4 X|S, Z|S", abs(theta(-1/z)**2/z + 0.5j*theta(z/4)**2) < TOL and abs(theta(-2/z)**2/z + 0.25j*theta(z/8)**2) < TOL)
C, Y = etaq({1: 8, 2: 8}, z), etaq({2: 16, 1: -8}, z)
ok("H4 level 2: C = Y(X-64Y), Delta = Y(X-64Y)^2", abs(C-Y*(T(z)**2-64*Y)) < TOL and abs(etaq({1: 24}, z)-Y*(T(z)**2-64*Y)**2) < TOL)
