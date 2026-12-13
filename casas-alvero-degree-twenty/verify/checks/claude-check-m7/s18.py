"""Check 18, index 5: J = {7,8,10,16,17}, prime 19 (Claude, 2026-12-13).
Exact integer polynomials b_i in the off-J witnesses (J slots y = 1, centroid 1, b20 = 1, b19 = -1)."""
import sympy as sp
from math import comb
from itertools import product
J = (7, 8, 10, 16, 17)
off = [k for k in range(7, 19) if k not in J]
y = {k: sp.Symbol(f"y{k}") for k in off}
b = {20: sp.Integer(1), 19: sp.Integer(-1)}
for k in range(18, 6, -1):
    yk = 1 if k in J else y[k]
    b[k] = sp.expand(-sum(comb(20 - k, i - k) * b[i] * yk ** (i - k) for i in range(k + 1, 21)))
E = sp.expand((sum(comb(20, i) * b[i] for i in range(7, 21))))
assert all(c % 19 == 0 for c in sp.Poly(E, *y.values()).coeffs())
E = sp.expand(E / 19)
z0 = {v: 0 for v in y.values()}
B = {i: int(b[i].subs(z0)) for i in range(7, 21)}
print("B7 mod 361 =", B[7] % 361, " B8 mod 19 =", B[8] % 19, " E(0) mod 19 =", int(E.subs(z0)) % 19)
def lin(p):
    P = sp.Poly(p, *y.values())
    return {k: int(P.coeff_monomial(y[k])) % 19 for k in off if P.coeff_monomial(y[k]) % 19}
print("linear part of b7 mod 19:", lin(b[7]), "  of E:", lin(E))
# first appearance (lowest total degree) of each off slot in b7 and E, with its pure-power coefficient
for name, p in (("b7", b[7]), ("E", E)):
    P = sp.Poly(p, *y.values()); out = {}
    for k in off:
        for d in range(1, 14):
            c = P.coeff_monomial(y[k] ** d)
            if c % 19:
                out[k] = (d, int(c) % 19); break
    print(name, "first pure power (degree, coeff mod 19):", out)

# ---- Case I: a nonzero outer label among slots 9, 15, 18 (pivot = first nonzero, label 1) ----
x9, x15, x18, z, t1, t2 = sp.symbols("x9 x15 x18 z t1 t2")
X = {9: x9, 15: x15, 18: x18}
L = 13 * x9 + 15 * x15 + 18 * x18
HL = lambda w: 14 * L + 5 * w - (14 * L + 5) * w ** 12
Elin = 17 * x9 + 18 * x15 + 3 * x18
print("Case I (Groebner over GF(19)):")
for S in [s for n in (1, 2, 3) for s in __import__("itertools").combinations((9, 15, 18), n)]:
    p = S[0]; eqs = [X[p] - 1, Elin]; ts = [t1, t2]
    for k in (9, 15, 18):
        if k not in S: eqs.append(X[k])
    for n_, k in enumerate(S[1:]):
        eqs += [HL(X[k]), X[k] * ts[n_] - 1]
    G = sp.groebner(eqs, t1, t2, x9, x15, x18, modulus=19, order="lex")
    print("  nonzero", S, "->", "EMPTY" if list(G.exprs) == [1] else list(G.exprs))
# the surviving all-ones point: H, simplicity at 1, and the order-q^2 term of E in x14
Lv = (13 + 15 + 18) % 19
H1 = sp.Poly(14 * Lv + 5 * z - (14 * Lv + 5) * z ** 12, z, modulus=19)
print("  all ones: L =", Lv, " H =", H1.as_expr(), " H'(1) =", sp.Poly(sp.diff(H1.as_expr(), z), z, modulus=19).eval(1))
q, x14 = sp.symbols("q x14")
sub = {y[9]: q, y[15]: q, y[18]: q, y[14]: q * x14, y[11]: 0, y[12]: 0, y[13]: 0}
P = sp.Poly(sp.expand(E.subs(sub)), q)
quad = sp.Poly(P.coeff_monomial(q ** 2), x14, modulus=19)
print("  E at q^1:", P.coeff_monomial(q) % 19, "  E at q^2:", quad.as_expr())
# confirm slots 11,12,13 have no monomial of degree <= 2 in E
PE = sp.Poly(E, *y.values())
low = [mm for mm in PE.monoms() if sum(mm) <= 2 and any(mm[off.index(k)] for k in (11, 12, 13)) and PE.coeff_monomial(mm) % 19]
print("  degree <= 2 monomials of E involving 11, 12, 13:", low)
print("  gcd(quad, H) =", sp.gcd(quad, H1), " quad(0) =", quad.eval(0))
# ---- Case II: determinants for an outer slot n in 11..14 (l = 16 - n) ----
Pb = sp.Poly(b[7], *y.values())
print("Case II determinants a*gamma - b*beta:")
for n in (11, 12, 13, 14):
    l = 16 - n
    beta, gamma = int(Pb.coeff_monomial(y[n] ** l)) % 19, int(PE.coeff_monomial(y[n] ** l)) % 19
    # no pure-outer monomial of lower degree in slots <= n: check every monomial in slots 11..n has degree >= l
    for poly in (Pb, PE):
        for mm in poly.monoms():
            ks = [off[j] for j, e in enumerate(mm) if e]
            if ks and all(11 <= kk <= n for kk in ks) and poly.coeff_monomial(mm) % 19:
                assert sum(mm) >= l, (n, mm)
    bad = []
    for i, j, k in product((0, 1), repeat=3):
        a_ = (13 * i + 15 * j + 18 * k - 1) % 19; bb = (17 * i + 18 * j + 3 * k) % 19
        assert a_ != 0
        if (a_ * gamma - bb * beta) % 19 == 0: bad.append((i, j, k))
    print("  n", n, "l", l, "beta", beta, "gamma", gamma, "vanishing for (i,j,k) in", bad)
quadz = sp.Poly(quad.as_expr().subs(x14, z), z, modulus=19)
print("  gcd(quad(z), H(z)) over GF(19) =", sp.gcd(quadz, H1).as_expr())
# ---- Case II, equal bits: 16 assignments, resultants in characteristic 0 (Singular) ----
u, v = sp.symbols("u v")
xx = sp.Symbol("x")
f = sp.expand(sum(comb(20, i) * b[i] * xx ** i for i in range(7, 21)))
lines = ['ring R = 0, (v, u), dp;', 'poly g1, gu, gv, r1, r2;']
cases = []
for bit in (0, 1):
    for c12, c13, c14 in product((0, 1), repeat=3):
        sub = {y[9]: bit * u, y[15]: bit * u, y[18]: bit * u, y[12]: c12 * u, y[13]: c13 * u, y[14]: c14 * u, y[11]: v}
        g = sp.expand(sp.cancel(f.subs(sub) / xx ** 7))
        g1 = sp.expand(g.subs(xx, 1)); gu = sp.expand(g.subs(xx, u)); gv = sp.expand(v * g.subs(xx, v))
        cases.append((bit, c12, c13, c14))
        lines += [f"g1 = {sp.sstr(g1).replace('**', '^')};", f"gu = {sp.sstr(gu).replace('**', '^')};",
                  f"gv = {sp.sstr(gv).replace('**', '^')};",
                  "r1 = resultant(gv, g1, v); r2 = resultant(gv, gu, v);",
                  f'print("case {bit}{c12}{c13}{c14}: r1 is zero: " + string(r1 == 0) + ", r2 is zero: " + string(r2 == 0) + ", deg gcd(r1, r2) in u = " + string(deg(gcd(r1, r2))));']
lines.append("quit;")
import os, re, subprocess
side = os.path.join(os.environ.get("CHECK_SIDE_DIR", "."), "s18res.sing")  # goldcheck runs write to a temp dir
open(side, "w").write("\n".join(lines))
out = subprocess.run(["Singular", "-q", side], capture_output=True, text=True, timeout=1800)
got = out.stdout.strip().splitlines()
pat = re.compile(r"case \d{4}: r1 is zero: [01], r2 is zero: [01], deg gcd\(r1, r2\) in u = -?\d+")
if out.returncode != 0 or out.stderr.strip() or len(got) != len(cases) or not all(pat.fullmatch(x) for x in got):
    raise RuntimeError(f"Singular failed or gave malformed output (exit {out.returncode}): {out.stdout[:300]} {out.stderr[-300:]}")
print(out.stdout.strip())
E0 = int(E.subs(z0)); print("E(0) mod 361 =", E0 % 361, "; B7/19 mod 19 =", (B[7] // 19) % 19)
