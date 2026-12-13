"""Check 21, index 3, outer branch (Claude, fix round 4, 2026-12-13). Root near z = -1 of F(z) = P(z)(20 - r) - P(1) z^12 (20 - r z), P = 5z^4 + 2a z^3 + 16a^3 z, over F_19, as a series
in a, r truncated at weight 2i + 7j <= W (v(a) = 2/56, v(r) = 7/56 at d = 9/56; weight 14 = v(r^2)).
Series are dicts {(i, j): c}. Fixed-point iteration s <- s - F(-1+s)/F'(-1) gains at least one weight unit per step."""
p, W = 19, 14
def mul(x, y):
    o = {}
    for (i, j), c in x.items():
        for (k, l), d in y.items():
            if 2*(i+k) + 7*(j+l) <= W:
                o[(i+k, j+l)] = (o.get((i+k, j+l), 0) + c*d) % p
    return {k: v for k, v in o.items() if v}
def add(*xs):
    o = {}
    for x in xs:
        for k, v in x.items():
            o[k] = (o.get(k, 0) + v) % p
    return {k: v for k, v in o.items() if v}
def sc(c, x): return {k: c*v % p for k, v in x.items() if c*v % p}
def pw(x, n):
    o = {(0, 0): 1}
    for _ in range(n): o = mul(o, x)
    return o
A, R, ONE = {(1, 0): 1}, {(0, 1): 1}, {(0, 0): 1}
import os, sys
MUT = os.environ.get("MUT", "")
C3 = 3 if MUT == "c3" else 2  # mutant: coefficient of a z^3 changed
C1 = 15 if MUT == "c1" else 16  # mutant: coefficient of a^3 z changed
def P(z): return add(sc(5, pw(z, 4)), sc(C3, mul(A, pw(z, 3))), sc(C1, mul(pw(A, 3), z)))
def F(z):
    return add(mul(P(z), add(sc(20, ONE), sc(-1, R))), sc(-1, mul(mul(P(ONE), pw(z, 12)), add(sc(20, ONE), sc(-1, mul(R, z))))))
m1 = {(0, 0): p - 1}
# F'(-1) at a = r = 0: d/dz [5z^4*20 - 5*z^12*20] = 100(4z^3 - 12 z^11) at -1 = 100(-4 + 12) = 800
lin = 800 % p
assert lin and F(m1) == {} or all(2*i+7*j > 0 for (i, j) in F(m1)), "F(-1) must vanish at a = r = 0"
inv = pow(lin, -1, p)
s = {}
for it in range(40):
    res = F(add(m1, s))
    if not res: break
    s = add(s, sc(-inv, res))
assert not F(add(m1, s)), "no convergence"
for (i, j) in sorted(s, key=lambda k: (2*k[0] + 7*k[1], k)):
    print(f"a^{i} r^{j}   v = {2*i+7*j}/56   coefficient {s[(i, j)]}")
low = {k: v for k, v in s.items() if 2*k[0] + 7*k[1] <= 7}  # every term of valuation at most v(r)
print("terms of valuation <= v(r):", low)
if low != {(1, 0): 2, (0, 1): 5}:
    print("FAIL: the root is not -1 + 2a + 5r + o(r)")
    sys.exit(1)
print("PASS: root = -1 + 2a + 5r + o(r); the a^2 and a^3 coefficients are 0 mod 19")
