"""Check 27, r = 11, pivot 7, D != 0, the three tuples with P'(x10) = 0 (Claude, 2026-12-13; own code, after
NOTE_CORE Check 27 and s27d.out). Index 13, J' = {12,13,15,16,17,18}, I = {11,12,13,15,16}, q = y7, Z_k = y_k/q.

Scaled equation of a near-zero root (exact to first order in q):
  beta11 = 1, beta12 = q R (R = b12/b11 mod 17 at the indicator), beta_k = -sum_{k<i<=12} C(20-k,i-k) beta_i Z_k^(i-k),
  a(z) = sum_{k=7}^{12} A_k beta_k z^(k-7), top K z^10 T(qz)/T(0) with T(x) = sum_{i=17}^{20} C(20,i) b_i x^(i-17),
  T(qz)/T(0) = 1 - (190/1140) q z + O(q^2); K fixed by V(1) = 0 (y7 = q is a root). Multiply through by (1 - q/6):
  V(z) = (1 - q/6) a(z) - a(1) z^10 (1 - q z / 6).
E/q = F1(Z) + q F2(Z) + O(q^2) with the forms of s27d (displacements, e^2 and E(0) enter at valuation >= 1).
Cases (labels from s27d.out):
  A  (6,6,0): H(0) = 0 simple, 6 simple. y8 = y9. Label 0: two roots, exact 0 and rho. y10 = y14 merges (F2 = 7*36 != 0),
     so {y10, y14} = {rho, 0}: A1 y10 = rho, y14 = 0 (Codex); A2 y10 = 0, y14 = rho (not in Codex's text).
  B  (12,1,12): x10 double; y10 != y14 (merge would give F2 = 7(1-12)^2 != 0); y8 = y10 or y8 = y14.
  C  (9,4,9): x10 double; ramified: parameter X = Z10 - 9, solve V(Z9) = V(Z10) = DD(10,14) = 0 for Z9, Z14, q.
First-order cases: Z = x + q c; collect order q; rank of the root-equation block and consistency of the whole."""
import sys

from math import comb

import sympy as sp

P = 17
A = {i: comb(20, i) // P for i in range(7, 13)}
q, z, u, v = sp.symbols("q z u v")
Z = {k: sp.Symbol(f"Z{k}") for k in (8, 9, 10, 14)}
inv = lambda n: pow(n % P, -1, P)

# indicator top: b20..b17 = 1,-1,1,-1; slots 16,15,13,12,11 at 1 (J' or I), 14 small (0)
b = {20: 1, 19: -1, 18: 1, 17: -1}
for k in range(16, 10, -1):
    y = 0 if k == 14 else 1
    b[k] = -sum(comb(20 - k, i - k) * b[i] * y ** (i - k) for i in b if i > k)
assert b[11] % P, "b11 must be a unit"
R = b[12] * inv(b[11]) % P
import os
MUT = os.environ.get("MUT", "")
if MUT == "R":
    R = (R + 1) % P
s6 = (190 * inv(1140)) % P  # T(qz)/T(0) = 1 - s6 q z
print(
    f"b11 mod 17 = {b[11] % P}, R = b12/b11 mod 17 = {R}, 190/1140 mod 17 = {s6} (1/6 = {inv(6)})"
)


def Vpoly(Zs):
    """Scaled equation polynomial in z, coefficients polynomial in q and the Z's (Zs[7..10])."""
    beta = {11: sp.Integer(1), 12: q * R}
    for k in range(10, 6, -1):
        beta[k] = sp.expand(
            -sum(
                comb(20 - k, i - k) * beta[i] * Zs[k] ** (i - k)
                for i in range(k + 1, 13)
            )
        )
    a = sum(A[k] * beta[k] * z ** (k - 7) for k in range(7, 13))
    return sp.expand((1 - s6 * q) * a - a.subs(z, 1) * z**10 * (1 - s6 * q * z))


# forms F1, F2 of E in y7, y8, y9, y10, y14 (recomputed here from Epoly, as in s27d)
from s17gen import Epoly

V_, wt, E = Epoly(
    (12, 13, 15, 16, 17, 18),
    {11, 12, 13, 15, 16},
    lambda k: 6 if k in (11, 12, 13, 15, 16) else 2,
    12,
)
small = [7, 8, 9, 10, 14]
Fm = {1: 0, 2: 0}
for mm, c in E.items():
    if mm[V_.index(11)]:
        continue
    deg = sum(mm[V_.index(k)] for k in small)
    if deg in Fm:
        Fm[deg] += (c % P) * sp.Mul(
            *[(sp.Integer(1) if k == 7 else Z[k]) ** mm[V_.index(k)] for k in small]
        )
print("F1 =", sp.expand(Fm[1]), "  F2 =", sp.expand(Fm[2]))


def DD(Vz, a1, a2):
    """Divided difference (V(a1) - V(a2))/(a1 - a2) as a polynomial."""
    p = sp.Poly(Vz, z)
    return sp.expand(
        sum(
            c * sum(a1**i * a2 ** (m - 1 - i) for i in range(m))
            for (m,), c in p.terms()
            if m
        )
    )


def red(e):
    return sp.Poly(sp.expand(e), q, *Z.values()).set_modulus(P) if e != 0 else None


def first_order(name, x, eqs, fixed):
    """x: labels; eqs: list of (tag, expression in Z, q); fixed: Z's fixed exactly (dict). Order-q linear system."""
    c = {k: sp.Symbol(f"c{k}") for k in Z if k not in fixed}
    sub = {Z[k]: (fixed[k] if k in fixed else x[k] + q * c[k]) for k in Z}
    rows, rhs, tags = [], [], []
    for tag, e in eqs:
        s = sp.expand(e.subs(sub))
        s0 = sp.expand(s.subs(q, 0))
        assert sp.Integer(s0) % P == 0, (name, tag, "order 0 fails", s0 % P)
        s1 = sp.expand(sp.diff(s, q).subs(q, 0))
        rows.append([int(sp.Integer(s1.coeff(c[k]))) % P for k in c])
        rhs.append(int(-sp.Integer(s1.subs({c[k]: 0 for k in c}))) % P)
        tags.append(tag)
    M = sp.Matrix(rows)
    Mg = M.row_join(sp.Matrix(rhs))
    rk = lambda m: len(
        sp.GF(P)
        and m.applyfunc(lambda t: t % P).rref(
            iszerofunc=lambda t: t % P == 0, simplify=lambda t: t % P
        )[1]
    )
    rM, rMg = rank_mod(M), rank_mod(Mg)
    roots = [i for i, t in enumerate(tags) if t != "E/q"]
    rR = rank_mod(M.extract(roots, list(range(M.shape[1]))))
    print(
        f"{name}: unknowns {list(c)}, equations {tags}\n   rank(all but E/q) = {rR}, rank(M) = {rM},"
        f" rank([M|g]) = {rMg} -> {'INCONSISTENT' if rMg > rM else 'consistent'}",
        flush=True,
    )
    print(f"   rank([M|g]) = n + 1 = {len(c) + 1}: {rMg == len(c) + 1} (residues of all corrections and of q forced to 0)")
    return rMg == len(c) + 1


def rank_mod(M):
    M = [[int(t) % P for t in row] for row in M.tolist()]
    rk, cols = 0, len(M[0]) if M else 0
    for col in range(cols):
        piv = next((i for i in range(rk, len(M)) if M[i][col]), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        iv = inv(M[rk][col])
        M[rk] = [t * iv % P for t in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][col]:
                f = M[i][col]
                M[i] = [(a - f * b_) % P for a, b_ in zip(M[i], M[rk])]
        rk += 1
    return rk


Zs = {7: sp.Integer(1), 8: Z[8], 9: Z[9], 10: Z[10]}
Vz = Vpoly(Zs)
Eq = sp.expand(Fm[1] + q * Fm[2])
if MUT == "noE":
    Eq = sp.Integer(0)
if MUT == "F2":
    Eq = sp.expand(Eq + q * Z[9] ** 2)  # E/q through order q
H0 = sp.Poly(Vz.subs(q, 0), z)
ok = {}

# tuple A
xA = {8: 6, 9: 6, 10: 0, 14: 0}
HA = sp.Poly(H0.as_expr().subs({Z[8]: 6, Z[9]: 6, Z[10]: 0}), z, modulus=P)
print(
    "A: H(0), H'(0), H(6), H'(6) mod 17 =",
    [
        int(HA.eval(0)) % P,
        int(HA.diff(z).eval(0)) % P,
        int(HA.eval(6)) % P,
        int(HA.diff(z).eval(6)) % P,
    ],
)
eqA = [
    ("V8", Vz.subs(z, Z[8])),
    ("V9", Vz.subs(z, Z[9])),
    ("eq8=9", Z[8] - Z[9]),
    ("E/q", Eq),
]
ok["A1"] = first_order(
    "A1 y10 = rho, y14 = 0", xA, eqA + [("V10", Vz.subs(z, Z[10]))], {14: 0}
)
ok["A2"] = first_order(
    "A2 y10 = 0, y14 = rho", xA, eqA + [("V14", Vz.subs(z, Z[14]))], {10: 0}
)

# tuple B
xB = {8: 12, 9: 1, 10: 12, 14: 12}
HB = sp.Poly(H0.as_expr().subs({Z[8]: 12, Z[9]: 1, Z[10]: 12}), z, modulus=P)
print(
    "B: H(12), H'(12), H''(12), H(1), H'(1) mod 17 =",
    [
        int(HB.eval(12)) % P,
        int(HB.diff(z).eval(12)) % P,
        int(HB.diff(z).diff(z).eval(12)) % P,
        int(HB.eval(1)) % P,
        int(HB.diff(z).eval(1)) % P,
    ],
)
eqB = [
    ("V8", Vz.subs(z, Z[8])),
    ("V9", Vz.subs(z, Z[9])),
    ("V10", Vz.subs(z, Z[10])),
    ("DD10,14", DD(Vz, Z[14], Z[10])),
    ("E/q", Eq),
]
ok["B8=10"] = first_order("B y8 = y10", xB, eqB + [("eq8=10", Z[8] - Z[10])], {})
ok["B8=14"] = first_order("B y8 = y14", xB, eqB + [("eq8=14", Z[8] - Z[14])], {})

# tuple C (ramified)
X = sp.Symbol("X")
HC = sp.Poly(H0.as_expr().subs({Z[8]: 9, Z[9]: 4, Z[10]: 9}), z, modulus=P)
print(
    "C: H(9), H'(9), H''(9) mod 17 =",
    [int(HC.eval(9)) % P, int(HC.diff(z).eval(9)) % P, int(HC.diff(z).diff(z).eval(9)) % P],
)
for k8 in (10, 14):
    s1, s2, t1, t2, k1, k2 = sp.symbols("s1 s2 t1 t2 k1 k2")
    Z9s, Z14s, qs, Z10s = (
        4 + s1 * X + s2 * X**2,
        9 + t1 * X + t2 * X**2,
        k1 * X + k2 * X**2,
        9 + X,
    )
    sub = {
        Z[9]: Z9s,
        Z[10]: Z10s,
        Z[14]: Z14s,
        Z[8]: (Z10s if k8 == 10 else Z14s),
        q: qs,
    }
    G = [
        sp.expand(Vz.subs(z, Z[9]).subs(sub)),
        sp.expand(Vz.subs(z, Z[10]).subs(sub)),
        sp.expand(DD(Vz, Z[14], Z[10]).subs(sub)),
    ]
    G = [sp.Poly(g, X) for g in G]
    assert all(int(g.coeff_monomial(1)) % P == 0 for g in G)
    sol = {}
    for order, unk in ((1, (s1, t1, k1)), (2, (s2, t2, k2))):
        lin = [sp.expand(g.coeff_monomial(X**order).subs(sol)) for g in G]
        Jm = sp.Matrix([[int(sp.Integer(l.coeff(w))) % P for w in unk] for l in lin])
        rhs = sp.Matrix(
            [int(-sp.Integer(l.subs({w: 0 for w in unk}))) % P for l in lin]
        )
        det = int(Jm.det()) % P
        assert det, f"C y8=y{k8}: Jacobian singular at order {order}"
        solv = (Jm.inv_mod(P) * rhs).applyfunc(lambda t: int(t) % P)
        sol.update(dict(zip(unk, solv)))
        print(
            f"C y8 = y{k8}: order {order} det = {det}, (Z9, Z14, q) coefficients = {list(solv)}"
        )
    Ec = sp.Poly(
        sp.expand(
            Eq.subs({Z[8]: sub[Z[8]], Z[9]: Z9s, Z[10]: Z10s, Z[14]: Z14s, q: qs}).subs(
                sol
            )
        ),
        X,
    )
    e0, e1, e2 = (int(Ec.coeff_monomial(X**i)) % P for i in (0, 1, 2))
    print(
        f"   q = {sol[k1]} X + {sol[k2]} X^2;  E/q = {e0} + {e1} X + {e2} X^2 (mod 17)"
    )
    ok[f"C8={k8}"] = sol[k1] == 0 and sol[k2] != 0 and e0 == e1 == 0 and e2 != 0
print("ALL CASES EXCLUDED:", all(ok.values()), ok)
sys.exit(0 if all(ok.values()) else 1)
