"""Check 27, r = 11, pivot 7, D != 0 (Claude, 2026-12-13): replaces the all-points route of s27a.py (Singular radical
on 1850 points ran out of time/memory). Follows the structure of NOTE_CORE Check 27 and checks each fact with own code.
Index 13, J' = {12,13,15,16,17,18} (y18 = 1 + e, e^2 = O(17)), I = {11,12,13,15,16}, r = 11, t = 1/6.
Small witnesses 7, 8, 9, 10, 14 (labels x = y/q, x7 = 1); unit 11 with displacement d11, v(d11) >= 1/2.
(1) Forms of E = f(1)/17 by degree in the small witnesses, mod 17; d11 terms below valuation one.
(2) Merger chain: F1; F2 after y14 = y10; F3 after y9 = y10; F4 after y8 = y10; F5 after y7 = y10.
(3) Low ideal (pivot 7, D != 0) with x8 = x9 = x10 and F4(1, x10) = 0; and with P'(x10) = 0, P = z H(z)."""

import subprocess

import sympy as sp

from low17 import system
from s17gen import Epoly

P = 17
J = (12, 13, 15, 16, 17, 18)
I = {11, 12, 13, 15, 16}
V, wt, E = Epoly(J, I, lambda k: 6 if k in I else 2, 12)
print("V =", V, " weights", wt, " E0 mod 17 =", E[(0,) * len(V)] % P)
Y = {k: sp.Symbol(f"y{k}") for k in V}
small = [k for k in V if k not in I]

# (1) displacement terms below valuation one: weight 6 * e11 + 2 * deg < 12
bad = [
    (mm, c % P)
    for mm, c in E.items()
    if mm[V.index(11)] in (1, 2)
    and 6 * mm[V.index(11)] + 2 * sum(mm[V.index(k)] for k in small) < 12
    and c % P
]
print("d11 terms below valuation one with nonzero coefficient mod 17:", bad)

F = {}
for mm, c in E.items():
    if mm[V.index(11)]:
        continue
    deg = sum(mm[V.index(k)] for k in small)
    if 1 <= deg <= 5:
        F[deg] = F.get(deg, 0) + (c % P) * sp.Mul(
            *[Y[k] ** mm[V.index(k)] for k in small]
        )
F = {k: sp.Poly(v, *[Y[i] for i in small], modulus=P) for k, v in F.items()}


def sym(p):
    return sp.Poly(p.as_expr(), *[Y[i] for i in small], modulus=P)


print("F1 =", F[1].as_expr())
CODEX = {
    2: 7 * (Y[9] - Y[10]) ** 2,
    3: 4 * (Y[8] - Y[10]) ** 3,
    4: 8 * Y[10] ** 4
    + 2 * Y[7] * Y[10] ** 3
    + 14 * Y[7] ** 2 * Y[10] ** 2
    + 2 * Y[7] ** 3 * Y[10]
    + 8 * Y[7] ** 4,
    5: 16 * Y[10] ** 5,
}
sub = {}
for stage, (k, merge) in enumerate(
    [(2, (14, 10)), (3, (9, 10)), (4, (8, 10)), (5, (7, 10))]
):
    sub[Y[merge[0]]] = Y[merge[1]]
    lower = [
        sym(sp.Poly(F[j].as_expr().subs(sub), *[Y[i] for i in small], modulus=P))
        for j in range(1, k)
    ]
    Fk = sp.Poly(F[k].as_expr().subs(sub), *[Y[i] for i in small], modulus=P)
    print(
        f"after y{merge[0]} = y{merge[1]}: lower forms identically zero: {all(l.is_zero for l in lower)};"
        f" F{k} = {Fk.as_expr()};  minus Codex's form: "
        f"{(Fk - sp.Poly(CODEX[k], *[Y[i] for i in small], modulus=P)).as_expr()}"
    )
x = sp.Symbol("x")
F4 = sp.Poly(
    F[4]
    .as_expr()
    .subs({Y[14]: Y[10], Y[9]: Y[10], Y[8]: Y[10]})
    .subs({Y[7]: 1, Y[10]: x}),
    x,
    modulus=P,
)
print("quartic F4(1, x) =", F4.as_expr())

# (3) small sub-ideals of the low system
eqs, vars_, H, D, a = system(11, 7, False)
z = sp.Symbol("z")
X = {i: sp.Symbol(f"x{i}") for i in (8, 9, 10)}
Pz = sp.expand(z * H)
dP10 = sp.expand(sp.diff(Pz, z).subs(z, X[10]))


def sing(extra, tag):
    allq = list(eqs) + list(extra)
    src = (
        f"option(redSB); ring R = 17,({','.join(vars_)}),dp; ideal I = "
        + ",".join(str(sp.expand(e)).replace("**", "^") for e in allq)
        + "; ideal G = std(I); print(vdim(G)); ideal Rd = std(radical(G)); print(vdim(Rd));"
        + f" ring S = 17,({','.join(vars_)}),lp; ideal L = fglm(R, Rd); print(L); quit;"
    )
    src = 'LIB "primdec.lib";' + src
    out = subprocess.run(
        ["Singular", "-q"], input=src, capture_output=True, text=True, timeout=1800
    ).stdout
    print(tag, " ".join(out.split()), flush=True)


sing(
    [X[8] - X[10], X[9] - X[10], F4.as_expr().subs(x, X[10])],
    "x8 = x9 = x10, F4 = 0 :: vdim, radical vdim, lex basis:",
)
sing([dP10], "P'(x10) = 0 :: vdim, radical vdim, lex basis:")
dP1 = sp.diff(Pz, z).subs(z, 1)
print(
    "P'(1) at x8 = x9 = x10 = 1:",
    sp.expand(dP1.subs({X[8]: 1, X[9]: 1, X[10]: 1})) % P,
    " H(1):",
    sp.expand(H.subs(z, 1).subs({X[8]: 1, X[9]: 1, X[10]: 1})) % P,
)
