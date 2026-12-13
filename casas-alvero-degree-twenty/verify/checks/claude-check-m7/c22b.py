"""Check 22 part B (Claude 2026-12-13, own code). Later pivot 9 at 19, r = 11.
(i) Inner endpoints e = 9, 10 with D' = 0 (block [7, e) rescaled with b_e as top): no solutions (Singular).
(ii) a9 at pivot 9 (x9 = 1): a9 = 0 forces x10 = 10; a10 = -10 at pivot 10; D(x10 = 10) != 0.
(iii) Inner polynomial at scale X = Z10 - 10 (u = Z7/X, v = Z8/X): recompute h* from (1); ideal facts:
     u = 0 => v = 0; else v = 0, u = 7 or v h*(v) = 0 with the stated quartic and u-relation; h*(2) != 0 always.
(iv) G(10 + X) with beta7 = beta8 = o(q): linear coefficient in X = 0 mod 19, coefficient of q = 17 (R = 0) or 10 (R = 10)."""

import subprocess
from math import comb

import sympy as sp

from low7 import A, Hpoly, z

P = 19


def sing(src):
    return subprocess.run(
        ["Singular", "-q"], input=src, capture_output=True, text=True, timeout=1200
    ).stdout


# (i) inner endpoints
for e in (9, 10):
    for j in range(7, e):
        xs = {
            i: (
                sp.Integer(0)
                if i < j
                else sp.Integer(1)
                if i == j
                else sp.Symbol(f"x{i}")
            )
            for i in range(7, e)
        }
        h, D, a = Hpoly(e, xs)
        free = [sp.Symbol(f"x{i}") for i in range(j + 1, e)]
        eqs = [sp.expand(x * h.subs(z, x)) for x in free] + [D]
        if j > 7:
            eqs.append(a[8])
        if not free:
            print(
                f"endpoint {e} pivot {j}: no free vars, values mod 19 {[sp.expand(q_) % P for q_ in eqs]}"
            )
            continue
        src = (
            f"ring R = 19,({','.join(map(str, free))}),dp; ideal I = "
            + ",".join(str(sp.expand(q_)).replace("**", "^") for q_ in eqs)
            + "; ideal G = std(I); print(vdim(G)); print(G); quit;"
        )
        print(f"endpoint {e} pivot {j}: vdim/basis", " ".join(sing(src).split())[:200])

# (ii)
x10 = sp.Symbol("x10")
h, D, a = Hpoly(11, {7: sp.Integer(0), 8: sp.Integer(0), 9: sp.Integer(1), 10: x10})
print(
    "pivot 9: a9 =",
    a[9],
    " roots mod 19:",
    [r for r in range(19) if sp.expand(a[9]).subs(x10, r) % P == 0],
    " D(10) mod 19 =",
    D.subs(x10, 10) % P,
)
h10, D10, a10 = Hpoly(
    11, {7: sp.Integer(0), 8: sp.Integer(0), 9: sp.Integer(0), 10: sp.Integer(1)}
)
print("pivot 10: a10 =", a10[10])

# (iii) inner polynomial: beta11 = 1, beta12 = O(q), Z9 = 1, Z10 = 10 + X, Z8 = X v, Z7 = X u; A(Xz)/X^3 at X -> 0
X, u, v, zz = sp.symbols("X u v zz")
beta = {11: sp.Integer(1), 12: sp.Integer(0)}
Zs = {10: 10 + X, 9: sp.Integer(1), 8: X * v, 7: X * u}
for k in (10, 9, 8, 7):
    beta[k] = sp.expand(
        -sum(comb(20 - k, i - k) * beta[i] * Zs[k] ** (i - k) for i in range(k + 1, 13))
    )
Az = sp.expand(sum(A[i] * beta[i] * (X * zz) ** (i - 7) for i in range(7, 12)))
AzP = sp.Poly(Az, X, zz, u, v)
low = [sp.Poly(sum(c * zz**m[1] * u**m[2] * v**m[3] for m, c in AzP.terms() if m[0] == k), zz, u, v, modulus=P) for k in (0, 1, 2)]
print("A(Xz) coefficients of X^0, X^1, X^2 vanish mod 19:", [p_.is_zero for p_ in low])
hstar = sp.Poly(sum(c * zz**m[1] * u**m[2] * v**m[3] for m, c in AzP.terms() if m[0] == 3), zz, u, v, modulus=P)
bb = -12 * 110 * v + 66 * 100 * v**2
codex = (
    14 * (-13 * bb * u - 78 * 110 * u**2 + 286 * 100 * u**3)
    - bb * zz
    + 550 * zz**2
    - 1500 * zz**3
)
print(
    "beta10, beta9 mod 19 at order X^0, X^1:",
    sp.Poly(beta[10], X).all_coeffs()[::-1],
    [c % P for c in sp.Poly(beta[9], X).all_coeffs()[::-1]],
)
print(
    "h* - Codex's h* mod 19:", (hstar - sp.Poly(codex, zz, u, v, modulus=P)).as_expr()
)
hs = codex
hu = sp.cancel(sp.expand(hs.subs(zz, u)) / u)
hv = sp.expand(v * hs.subs(zz, v))
S = lambda e: str(sp.expand(e)).replace("**", "^")
base = f"ring R = 19,(u,v,w),dp; ideal I0 = {S(hu)}, {S(hv)};"
print(
    "u = 0 => v^4 in ideal:",
    " ".join(
        sing(
            base + " ideal I = std(I0 + ideal(u)); print(reduce(v^4, I)); quit;"
        ).split()
    ),
)
o = sing(
    base + " ideal I = std(I0 + ideal(w*u - 1, v)); print(reduce(u - 7, I)); quit;"
)
print("u != 0, v = 0 => u = 7:", " ".join(o.split()))
o = sing(
    base
    + f" ideal I = std(I0 + ideal(w*u - 1, {S(hs.subs(zz, v))})); print(reduce(v^4 - 3*v^3 + 9*v^2 + 3*v - 9, I));"
    " print(reduce(u + 9*v^3 - 2*v^2 + 3*v - 1, I)); quit;"
)
print("u != 0, h*(v) = 0 => quartic, u-relation (0 0 expected):", " ".join(o.split()))
import flint

print(
    "v^4 - 3v^3 + 9v^2 + 3v - 9 mod 19 factors:",
    flint.nmod_poly([-9 % 19, 3, 9, -3 % 19, 1], 19).factor(),
)
o = sing(
    base
    + f" ideal I = std(I0 + ideal(w*u - 1)); print(reduce({S(hs.subs(zz, 2))}, I)); quit;"
)
print("h*(2) reduced mod the ideal (u != 0), nonzero expected:", " ".join(o.split()))

# (iv) G(10 + X) with top eliminated through the root q (Z = 1): (20 - q) A(Z) - (20 - qZ) Z^12 A(1)
q, R_ = sp.symbols("q R")
for R in (0, 10):
    beta = {11: sp.Integer(1), 12: q * R}
    Zs = {10: 10 + X, 9: sp.Integer(1)}
    for k in (10, 9):
        beta[k] = sp.expand(
            -sum(
                comb(20 - k, i - k) * beta[i] * Zs[k] ** (i - k)
                for i in range(k + 1, 13)
            )
        )
    Af = lambda t: sum(A[i] * beta[i] * t ** (i - 7) for i in range(9, 13))
    G = sp.expand(
        (20 - q) * Af(10 + X) - (20 - q * (10 + X)) * (10 + X) ** 12 * Af(sp.Integer(1))
    )
    Gp = sp.Poly(G, X, q)
    print(
        f"R = {R}: G(10) mod 19 = {Gp.coeff_monomial(1) % P}, coeff X = {Gp.coeff_monomial(X) % P}, coeff q = {Gp.coeff_monomial(q) % P},"
        f" coeff X^2 = {Gp.coeff_monomial(X**2) % P}"
    )

# h*(2) != 0 at every point (unit ideal), not just a nonzero normal form
for tag, extra in (("v = 0 branch", "v"), ("h*(v) = 0 branch", S(hs.subs(zz, v)))):
    o = sing(base + f" ideal I = std(I0 + ideal(w*u - 1, {extra}, {S(hs.subs(zz, 2))})); print(vdim(I)); print(I); quit;")
    print(f"h*(2) = 0 on the {tag}: vdim/basis (0 and 1 expected):", " ".join(o.split())[:80])
