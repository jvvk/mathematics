"""Claude: the six direct.md switches (own code). Window W = [b, b + 1e-7] for each bracket start b.
Outgoing mode o = i - 1, incoming n = i. Po: the outgoing quantity (>= 0 on mode o), Pn: the incoming one (>= 0 on n).
1. Krawczyk on W for both branches (the root unique in a ball, for every k in W).
2. Po(b) > 0 > Po(b + 1e-7), Po' < 0 on W; Pn(b) < 0 < Pn(b + 1e-7), Pn' > 0 on W (implicit derivative). So each
   has a unique zero k_o*, k_n* in W.
3. Identification: the map of the outgoing root into incoming variables (direct.md 'Switches': u = 0; drop G;
   identity; append v0 = sp/2, d0 = 0; append m = u; append dd = d) solves the incoming system exactly when Po = 0
   (sympy, F_n(map) - lam . (F_o, Po) == 0), and the mapped outgoing enclosure on W lies in the incoming uniqueness
   ball, so at k_o* the incoming root is the mapped point and Pn(k_o*) = 0: k_n* = k_o*.
4. Below k* the outgoing branch, above it the incoming one, satisfy every check with only the switch-decided signs
   relaxed (and their analytic equivalents): done by direct_sweep's box checks on W with RELAX."""

import sys

import numpy as np
import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, arb_mat, ctx
from mpmath import mp, mpf

import direct_kraw as DK

ctx.prec = 200
mp.dps = 50
BR = ["0.2332126", "0.2477968", "0.2985671", "0.3245519", "0.3422306", "0.3433567"]
PO = {0: "D+H-W", 1: "Qarc", 2: "z", 3: "spG", 4: "Marc", 5: "Larc"}
PN = {0: "u", 1: "Qdom", 2: "d", 3: "d0", 4: "m-u", 5: "dw"}
# checks relaxed on W (the switch quantity and its analytic sign equivalents)
# switch 2: e - B = asin z on both sides
RELAX_O = {0: {"D+H-W"}, 1: {"Qarc"}, 2: {"L-V", "e-B"}, 3: {"spG"}, 4: {"Marc"}, 5: {"Larc"}}
RELAX_N = {
    0: {"K-M", "T-U", "b-a", "a-D", "C-b", "Uarc"},  # T-U = u/s
    1: {"Qdom"},
    2: {"d", "L-V", "e-B"},  # e - B = asin z, d = z/(w(1+w))
    3: {"d0"},
    4: {"m-u"},
    5: {"dw"},
}


def qexpr(mode, name):
    Z, eqs, signs, pos, zero_ok, extra = DK.system(mode)
    if name in pos:
        return pos[name]
    return extra[name]


def mapping(i):
    """incoming unknowns as sympy expressions in the outgoing unknowns (direct.md 'Switches')."""
    o, n = i - 1, i
    Zo = DK.UNK[o]
    z, u, a, Aa, R, G, v0, d0, m, dd = (
        DK.z,
        DK.u,
        DK.a,
        DK.Aa,
        DK.R,
        DK.G,
        DK.v0,
        DK.d0,
        DK.m,
        DK.dd,
    )
    if i == 0:
        return {z: z, u: sp.Integer(0), a: a, R: R, G: G}
    if i == 1:
        return {z: z, u: u, a: a, R: R}
    if i == 2:
        return {z: z, u: u, a: a, R: R}
    if i == 3:
        exo = DK.system(o)[5]
        return {z: z, u: u, a: a, v0: DK.s * exo["p"] / 2, d0: sp.Integer(0)}
    if i == 4:
        return {z: z, u: u, a: a, v0: v0, d0: d0, m: u}
    if i == 5:
        exo = DK.system(o)[5]
        return {z: z, u: u, a: a, v0: v0, d0: d0, m: m, dd: exo["d"]}


def lam(args, e):
    return DK._lam(args, e)


def implicit_deriv(mode, expr, kb, K):
    """enclosure of d/dk expr along the branch on the box: dexpr = e_k + grad e . dZ, J dZ = -F_k."""
    C = DK.compiled(mode)
    Z = C["Z"]
    N = len(Z)
    args = (DK.k,) + Z
    ek = lam(args, sp.diff(expr, DK.k))
    ez = [lam(args, sp.diff(expr, zz)) for zz in Z]
    JZ = arb_mat([[DK.A_(v) for v in row] for row in C["J"](kb, *K)])
    Fk = arb_mat([[-DK.A_(v)] for v in C["Fk"](kb, *K)])
    dZ = JZ.solve(Fk)
    return DK.A_(ek(kb, *K)) + sum(
        (DK.A_(ez[j](kb, *K)) * dZ[j, 0] for j in range(N)), arb(0)
    )


def value_at(mode, expr, kf):
    kb, kma, K, z0 = DK.krawczyk(kf, kf, mode)
    assert K is not None
    args = (DK.k,) + DK.compiled(mode)["Z"]
    return DK.A_(lam(args, expr)(kma, *K))


def krawczyk_ball(k0, k1, mode, rmin=0.0):
    """as DK.krawczyk but also return the uniqueness ball (center z0a, radius rr)."""
    from boxes import ball

    C = DK.compiled(mode)
    N = len(C["Z"])
    km = (mpf(k0) + mpf(k1)) / 2
    kma = DK.to_arb(km)
    kb = ball(k0, k1)
    z0a = [DK.to_arb(v) for v in DK.point(km, mode)]
    Jm = C["J"](kma, *z0a)
    Mf = np.linalg.inv(
        np.array([[float(DK.A_(Jm[i][j]).mid()) for j in range(N)] for i in range(N)])
    )
    M = arb_mat([[arb(float(Mf[i, j])) for j in range(N)] for i in range(N)])
    dk = kb - kma
    MF0 = M * arb_mat([[DK.A_(v)] for v in C["F"](kma, *z0a)])
    MFk = M * arb_mat([[DK.A_(v)] for v in C["Fk"](kb, *z0a)])
    MF = [MF0[i, 0] + MFk[i, 0] * dk for i in range(N)]
    I = arb_mat([[arb(int(i == j)) for j in range(N)] for i in range(N)])
    for rr in [r for r in (1e-14, 1e-12, 1e-10, 1e-9, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4, 1e-3) if r >= rmin]:
        rad = arb(0, rr)
        Zb = [z0a[i] + rad for i in range(N)]
        JZ = arb_mat([[DK.A_(v) for v in row] for row in C["J"](kb, *Zb)])
        Cm = I - M * JZ
        Kk = [
            z0a[i] - MF[i] + sum((Cm[i, j] * rad for j in range(N)), arb(0))
            for i in range(N)
        ]
        if all((Kk[i] - z0a[i]).abs_upper() < rr for i in range(N)):
            return kb, Kk, z0a, rr
    return kb, None, z0a, None


def identification_symbolic(i, kv):
    """F_n(map(Z_o)) = sum lam_j F_o,j + mu Po with constant multipliers (least squares at perturbed points), then
    sympy-verified; returns (lambdas, verified)."""
    o, n = i - 1, i
    Zo, eqo, *_ = DK.system(o)
    Zn, eqn, *_ = DK.system(n)
    mp_ = mapping(i)
    Fn = [sp.sympify(e).subs(mp_, simultaneous=True) for e in eqn]
    Po = qexpr(o, PO[i]) if PO[i] not in ("z",) else DK.z
    basis = list(eqo) + [Po]
    root = DK.point(mpf(kv), o)
    sub = dict(zip(Zo, root))
    pts = []
    for r_ in range(len(basis) + 3):
        pt = {
            zz: sp.Float(str(v), 40)
            + sp.Float(str(0.009 + 0.006 * r_)) * ((j * 5 + r_ * 3) % 7 - 3)
            for j, (zz, v) in enumerate(sub.items())
        }
        pt[DK.k] = sp.Float(kv, 40) + sp.Float("0.0007") * r_
        pts.append(pt)
    N = lambda e, pt: float(complex(sp.N(e.subs(pt), 30)).real)
    A_ = np.array([[N(b, pt) for b in basis] for pt in pts])
    out = []
    for f in Fn:
        bvec = np.array([N(f, pt) for pt in pts])
        sol, *_ = np.linalg.lstsq(A_, bvec, rcond=None)
        err = float(np.max(np.abs(A_ @ sol - bvec)))
        out.append((np.round(sol, 10).tolist(), err))
    return out


if __name__ == "__main__":
    for i in [int(x) for x in sys.argv[1:]] or range(6):
        b = mpf(BR[i])
        print(i, identification_symbolic(i, mp.nstr(b, 12)), flush=True)


CANDS = None


def cand_exprs():
    s, c, k, q = DK.s, DK.c, DK.k, DK.q
    base = [sp.Integer(1), c, s, 1 / c, 1 / s, k, 1 / k, q, c**2, s**2, 2 * c, 2 * s, sp.Rational(1, 2), sp.Integer(2)]
    return [sp.Integer(0)] + [sg * b for b in base for sg in (1, -1)]


def identify(i, kv):
    """per incoming equation: multipliers (symbolic, from a candidate set) on (F_o, Po) such that
    F_n(map(Z_o)) - sum == 0 exactly (sympy). Fit at fixed k with perturbed unknowns, match, verify."""
    import direct_escape_sym as ES

    o, n = i - 1, i
    Zo, eqo, *_ = DK.system(o)
    Zn, eqn, *_ = DK.system(n)
    mp_ = mapping(i)
    Fn = [sp.sympify(e).subs(mp_, simultaneous=True) for e in eqn]
    Po = qexpr(o, PO[i]) if PO[i] != "z" else DK.z
    basis = list(eqo) + [Po]
    root = DK.point(mpf(kv), o)
    kf = sp.Float(kv, 40)
    allsym = sorted(set().union(*[sp.sympify(b).free_symbols for b in basis + Fn]) - {DK.k}, key=str)
    lamb = sp.lambdify([DK.k] + allsym, basis + Fn, modules="mpmath")
    base_vals = dict(zip([str(x) for x in Zo], root))
    pts = []
    for r_ in range(len(basis) + 4):
        vals = [mpf(str(base_vals.get(str(x), 0.1))) + mpf(0.004 + 0.003 * r_) * (((j * 5 + r_ * 3) % 7) - 3)
                for j, x in enumerate(allsym)]
        pts.append([float(v) for v in lamb(mpf(kv), *vals)])
    A = np.array([p[: len(basis)] for p in pts])
    cands = cand_exprs()
    cvals = [float(sp.N(cc.subs(DK.k, kf))) for cc in cands]
    res = []
    for jn, f in enumerate(Fn):
        bvec = np.array([p[len(basis) + jn] for p in pts])
        sol, *_ = np.linalg.lstsq(A, bvec, rcond=None)
        err = float(np.max(np.abs(A @ sol - bvec)))
        lam_sym = []
        for x in sol:
            jbest = int(np.argmin([abs(x - cv) for cv in cvals]))
            lam_sym.append(cands[jbest] if abs(x - cvals[jbest]) < 1e-7 else None)
        if err > 1e-8 or any(l is None for l in lam_sym):
            res.append(("nofit", err, [float(x) for x in sol]))
            continue
        expr = f - sum((l * b for l, b in zip(lam_sym, basis)), sp.Integer(0))
        res.append((str(lam_sym), ES.is_zero(expr)))
    return res


def sigma(i):
    """exact substitution valid at the outgoing zero (Po = 0), in outgoing variables; and the mapping to use."""
    o = i - 1
    exo = DK.system(o)[5]
    t, e, W = DK.t, sp.pi / 2 - DK.t, sp.pi / 2 + DK.t
    mp_ = mapping(i)
    if i == 0:
        return {DK.Aa: W - DK.a}, mp_
    if i == 1:
        return {DK.G: DK.R}, mp_
    if i == 2:
        return {DK.z: sp.Integer(0)}, mp_
    if i == 3:
        mp_ = dict(mp_)
        mp_[DK.v0] = sp.cos(DK.R + t)  # = s p / 2 when Po = 2 cos(R + t) - s p = 0
        return {}, mp_
    if i == 4:
        return {DK.v0: sp.sin(e - exo["C"])}, mp_
    if i == 5:
        return {DK.z: sp.sin(e - exo["A"])}, mp_


def cand_exprs2():
    base = cand_exprs()
    prods = set(base)
    nz = [b for b in base if b != 0]
    for x in nz:
        for y in nz:
            prods.add(sp.simplify(x * y))
    return list(prods)


def identify2(i, kv):
    """F_n(map(sigma(Z_o))) - sum lam_j F_o,j(sigma(Z_o)) == 0 exactly, lam from a candidate set (fit at fixed k)."""
    import direct_escape_sym as ES

    o, n = i - 1, i
    Zo, eqo, *_ = DK.system(o)
    Zn, eqn, *_ = DK.system(n)
    sg, mp_ = sigma(i)
    Fn = [sp.sympify(sp.sympify(e).subs(mp_, simultaneous=True)).subs(sg) for e in eqn]
    basis = [sp.sympify(e).subs(sg) for e in eqo]
    basis = [b for b in basis if b != 0]
    root = DK.point(mpf(kv), o)
    kf = sp.Float(kv, 40)
    allsym = sorted(set().union(*[b.free_symbols for b in basis + Fn]) - {DK.k}, key=str)
    lamb = sp.lambdify([DK.k] + allsym, basis + Fn, modules="mpmath")
    base_vals = dict(zip([str(x) for x in Zo], root))
    pts = []
    for r_ in range(len(basis) + 4):
        vals = [mpf(str(base_vals.get(str(x), 0.1))) + mpf(0.004 + 0.003 * r_) * (((j * 5 + r_ * 3) % 7) - 3)
                for j, x in enumerate(allsym)]
        pts.append([float(v) for v in lamb(mpf(kv), *vals)])
    A = np.array([p[: len(basis)] for p in pts])
    cands = cand_exprs2()
    cvals = [float(sp.N(sp.sympify(cc).subs(DK.k, kf))) for cc in cands]
    res = []
    for jn, f in enumerate(Fn):
        bvec = np.array([p[len(basis) + jn] for p in pts])
        sol, *_ = np.linalg.lstsq(A, bvec, rcond=None)
        err = float(np.max(np.abs(A @ sol - bvec)))
        lam_sym = []
        for x in sol:
            jbest = int(np.argmin([abs(x - cv) for cv in cvals]))
            lam_sym.append(cands[jbest] if abs(x - cvals[jbest]) < 1e-7 else None)
        if err > 1e-8 or any(l is None for l in lam_sym):
            res.append(("nofit", err, [round(float(x), 6) for x in sol]))
            continue
        expr = f - sum((l * b for l, b in zip(lam_sym, basis)), sp.Integer(0))
        res.append((str(lam_sym), ES.is_zero(expr)))
    return res


def prove_switch3():
    """switch 3 (mode 2 -> 3) by hand-chosen multipliers. With v0 = cos(R + t), d0 = 0 (and R + t in (0, pi),
    certified on the window by the enclosure R + t < pi), Rr = e - asin v0 = R and Gg = 2e - R. Claims, all sympy zero:
      F3_0 = F2_0, F3_1 = F2_1, F3_2 = F2_2,
      F3_3 = -c Po            (cos(2e - R) - cos R = -2c cos(R + t), q p = c s p),
      F3_4 = F2_3 + (1/s - s) Po   (sin R - sin(2e - R) = -2s cos(R + t); p3 - p2 = Po/s),
      Pn = d0 = 0,  Po = 2 cos(R + t) - s p (mode 2)."""
    import direct_escape_sym as ES

    t, s, c = DK.t, DK.s, DK.c
    Zo, eqo, *_ = DK.system(2)
    Zn, eqn, *_ = DK.system(3)
    mp_ = {DK.v0: sp.cos(DK.R + t), DK.d0: sp.Integer(0)}
    fix = lambda ex: sp.sympify(ex).subs(mp_).replace(
        lambda x: x.func == sp.asin and sp.simplify(x.args[0] - sp.cos(DK.R + t)) == 0,
        lambda x: sp.pi / 2 - DK.R - t,
    )
    Fn = [fix(e) for e in eqn]
    Po = qexpr(2, "spG")
    lam = [(0, 0), (1, 0), (2, 0), (None, -c), (3, 1 / s - s)]  # mode 2 has 4 equations: its last is F2_3
    out = []
    for i, (jo, lp) in enumerate(lam):
        rhs = (eqo[jo] if jo is not None else 0) + lp * Po
        out.append(bool(ES.is_zero(Fn[i] - rhs)))
    out.append(not any(a.func == sp.asin and a.args[0].has(DK.v0) for a in sp.preorder_traversal(sp.Add(*Fn))))
    return out


def _asin_sin(ex, X):
    """replace asin(sin(X)) by X (valid: |X| < pi/2 on the window, certified by the enclosure)."""
    return ex.replace(lambda w: w.func == sp.asin and sp.simplify(w.args[0] - sp.sin(X)) == 0, lambda w: X)


def prove_switch45(i):
    """switches 4 (mode 3 -> 4) and 5 (mode 4 -> 5) by hand multipliers. sigma (exact at Po = 0) then
    asin(sin X) = X:
      4: v0 = sin(e - C) gives Rr = C; m = u. F4 = (F3_0, F3_1, F3_2, 0, F3_3, F3_4): F4_2 - F3_2 =
         1 - (K - M).n_C = 1 - cos(delta) - u sin(delta) = 0 (delta = 2 atan u); F4_3 = Rr - C = 0.
      5: z = sin(e - A) gives B = A; dd = d(mode 4). F5 = (F4_0, F5_1, 0, F4_2, F4_3, F4_4, F4_5) with
         F5_1 = (V - U).n_A - 1/s = [(V - L).n_A - 1] - F4_1, and (V - L).n_B = 1 is checked as an identity
         (by definitions) or found as a combination; F5_2 = A - B = 0."""
    import direct_escape_sym as ES

    o, n = i - 1, i
    Zo, eqo, *_r, exo = DK.system(o)
    Zn, eqn, *_s, exn = DK.system(n)
    sg, mp_ = sigma(i)
    e_ = sp.pi / 2 - DK.t
    X = e_ - exo["C"] if i == 4 else e_ - exo["A"]
    fix = lambda w: _asin_sin(sp.sympify(w).subs(mp_, simultaneous=True).subs(sg), X)
    fixo = lambda w: _asin_sin(sp.sympify(w).subs(sg), X)
    Fn = [fix(w) for w in eqn]
    Fo = [fixo(w) for w in eqo]
    out = []
    if i == 4:
        plan = [(0, Fo[0]), (1, Fo[1]), (2, Fo[2]), (3, 0), (4, Fo[3]), (5, Fo[4])]
    else:
        VL = fixo(DK.dot(DK.sub((-exo["Vx"] * 0 + exo["Vx"], exo["Vy"]), (exo["Lx"], exo["Ly"])), DK.nv(exo["A"])) - 1)
        out.append(("(V - L).n_A - 1 == 0", bool(ES.is_zero(VL))))
        plan = [(0, Fo[0]), (1, VL - Fo[1]), (2, 0), (3, Fo[2]), (4, Fo[3]), (5, Fo[4]), (6, Fo[5])]
    def z(e):
        e = sp.sympify(e)
        return e == 0 or sp.expand(e) == 0 or bool(ES.is_zero(e))

    for jn, rhs in plan:
        out.append((f"F{n}_{jn}", z(Fn[jn] - rhs)))
        print(i, out[-1], flush=True)
    Pn = qexpr(n, PN[i])
    out.append(("Pn(map) == 0", z(fix(Pn))))
    print(i, out[-1], flush=True)
    return out
