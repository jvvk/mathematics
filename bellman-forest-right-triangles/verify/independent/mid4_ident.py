"""Claude: exact identification at the middle switches 6-11 (middle.md 'Switch proof': "the equations otherwise
coincide"). For switch i, with the outgoing root at k* (Fo = 0, Po = 0) and the mapping of mid4_switch:
  sigma: a substitution of outgoing unknowns that holds on {Fo = 0, Po = 0} (each justified in SIGMA's note, with
         the range facts it needs certified on the window boxes);
  claim: for every incoming equation j, mult_j * (Fn_j o map o sigma) = sum_l lam_jl (Fo_l o sigma), and
         Pn o map o sigma = sum_l nu_l (Fo_l o sigma), with constants lam, nu (functions of k only), proved by sympy.
Then map(Zo*) solves the incoming system at k* with Pn = 0, and the containment of mid4_switch (map of the outgoing
Krawczyk enclosure inside the incoming uniqueness ball) makes it the incoming root: k*_out = k*_in.
The constants are found by a numerical fit at fixed k (two k values: equal => k-free) and then checked exactly."""

import json
import sys

import numpy as np
import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from mpmath import mp, mpf

import direct_escape_sym as ES
import direct_kraw as DK
import mid4_kraw as MK
import mid4_switch as S

mp.dps = 40
t, s, c = MK.t, MK.s, MK.c


FOLDS = []  # (kind, argument) of every fold made: each range is certified on the outgoing enclosure (ranges())


def _fold(ex):
    """atan(tan x) = x (|x| < pi/2), acos(cos x) = x (0 <= x <= pi), asin(sin x) = x (|x| <= pi/2)."""
    ex = sp.sympify(ex)
    for f, g, kind in ((sp.atan, sp.tan, "half"), (sp.acos, sp.cos, "zero-pi"), (sp.asin, sp.sin, "half")):
        def rep(w, kind=kind):
            FOLDS.append((kind, w.args[0].args[0]))
            return w.args[0].args[0]

        ex = ex.replace(lambda w, f=f, g=g: w.func == f and w.args[0].func == g, rep)

    # asin(cos x) = pi/2 - x and acos(-cos x) = pi - x, both for 0 <= x <= pi
    def rep_ac(w):
        FOLDS.append(("zero-pi", w.args[0].args[0]))
        return sp.pi / 2 - w.args[0].args[0]

    def is_negcos(a):
        return a.is_Mul and len(a.args) == 2 and a.args[0] == -1 and a.args[1].func == sp.cos

    def rep_nc(w):
        x = w.args[0].args[1].args[0]
        FOLDS.append(("zero-pi", x))
        return sp.pi - x

    ex = ex.replace(lambda w: w.func == sp.asin and w.args[0].func == sp.cos, rep_ac)
    ex = ex.replace(lambda w: w.func == sp.acos and is_negcos(w.args[0]), rep_nc)
    return ex


def pieces(i):
    o, n = i - 1, i
    Mo, Mn = S.mod(o), S.mod(n)
    Zo, eqo, *_r, exo = Mo.system(o)
    Zn, eqn, *_s = Mn.system(n)
    mp_ = S.mapping(i)
    comp = [sp.sympify(e).subs({z: mp_[z] for z in Zn}, simultaneous=True) for e in list(eqn) + [S.qexpr(i, "n")]]
    return Mo, Zo, list(eqo), exo, comp


def sigma_of(i, exo=None):
    """substitution on the outgoing unknowns valid on {Fo = 0, Po = 0}; {} when the claim holds without one."""
    e_, Wn = sp.pi / 2 - t, sp.pi / 2 + t
    if i == 7:
        # Po7 = 0: cos(D + F) = -s = cos W, D + F in (0, pi) => D + F = W. Mode 6: D = X1 = a - 2 atan u1,
        # F = e + asin z, a = acos(ca): u1 = tan((a + F - W)/2)
        # with the mode 6 equations A = B (a = W - e + asin z, so ca = cos of it) and cos G = cJ, J = 2z, G = 2e - R
        # (R = e - asin v0, so v0 = sin(acos(2cz) - e)); then a + F - W = 2 asin z
        return {
            MK.ca: sp.cos(Wn - e_ + sp.asin(MK.z)),
            MK.u1s: sp.tan(sp.asin(MK.z)),
            MK.v0s: sp.sin(sp.acos(2 * c * MK.z) - e_),
        }
    if i == 6:
        # direct mode 5 has the equation A - B = 0 with A = W - a, B = e - asin z: a = W - e + asin z exactly
        # and Rr - C = 0 with Rr = e - asin v0, C = b + delta (delta = 2 atan u, b = a + 2 atan(s sin delta /
        # (1 - s cos delta))): v0 = sin(e - C)
        a5 = Wn - e_ + sp.asin(DK.z)
        dl = 2 * sp.atan(DK.u)
        C5 = a5 + 2 * sp.atan(s * sp.sin(dl) / (1 - s * sp.cos(dl))) + dl
        return {DK.a: a5, DK.v0: sp.sin(e_ - C5)}
    if i == 9:
        # Po9 = 0: cos C = cos a, C, a in (0, pi) => C = a. Mode 8: C = 2e - acos(cJ), a = W - e + asin z:
        # J = cos(3e - W - asin z)/c; then u1 = 0 and (Fo: s l = u1) l = 0
        return {MK.J_: sp.cos(3 * e_ - Wn - sp.asin(MK.z)) / c, MK.l: sp.Integer(0)}
    return {}


def atoms_of(i):
    """(outgoing-side, incoming-side) atom substitutions valid on {Fo = 0, Po = 0}, after sigma and folding."""
    e_, Wn = sp.pi / 2 - t, sp.pi / 2 + t
    if i == 7:
        dl1 = 2 * sp.atan(MK.u1s)
        T6 = sp.atan(s * sp.sin(dl1) / (1 - s * sp.cos(dl1)))
        T6s = _fold(T6.subs(sigma_of(7, None)))
        a = Wn - e_ + sp.asin(MK.z)
        R = 2 * e_ - sp.acos(2 * c * MK.z)
        # mode 6: C = b + dl1, b = a + 2 T6; equation R = C  =>  2 T6 = R - a - dl1 (dl1 = 2 asin z after sigma)
        out_side = {T6s: (R - a - 2 * sp.asin(MK.z)) / 2}
        # mode 7: dl1 = 2 atan(kappa tan((C - a)/2)), C = 2e - acos(2cz) = R; on the variety R - a = d + 2 T(d),
        # d = 2 asin z, and kappa tan(d/2 + T(d)) = tan(d/2) (half_angle_identity): the atan is asin z
        kap = (1 - s) / (1 + s)
        in_side = {sp.atan(kap * sp.tan((R - a) / 2)): sp.asin(MK.z)}
        return out_side, in_side
    if i in (6, 11):
        # S = D on the variety. Switch 11 (outgoing mode 10): Po11 = cos D - cos S, D, S in (0, pi). Switch 6
        # (incoming mode 6): Po6 = 0 is (K - O).n_D = 1 with T - K parallel to e_D in mode 5, so (T - O).n_D = 1, and
        # (T - O).e_D < 0 (checked): T's tangent point is D, the defining property of S. S = atan(TO_x/TO_y) +
        # acos(1/|TO|), so the substitution is acos(1/|TO|) -> D - atan(TO_x/TO_y)
        md = 10 if i == 11 else 6
        ex = MK.system(md)[5]
        Trx, Try = (ex["Trx"], ex["Try"]) if md == 10 else (sp.Integer(0), ex["h"])
        TO = (Trx + ex["y"], Try)
        at = sp.acos(1 / sp.sqrt(MK.dot(TO, TO)))
        rep = ex["D"] - sp.atan(TO[0] / TO[1])
        if i == 11:
            return {at: rep}, {}
        mp_ = S.mapping(6)
        tr = lambda e: sp.sympify(e).subs({z: mp_[z] for z in MK.UNK[6]}, simultaneous=True)
        return {}, {"pre": {tr(at): tr(rep)}}
    return {}, {}


def half_angle_identity():
    """kappa tan(d/2 + atan(s sin d/(1 - s cos d))) = tan(d/2), kappa = (1 - s)/(1 + s), for all d (with
    1 - s cos d > 0): checked as a rational identity in w = tan(d/2) and s."""
    w, ss = sp.symbols("w ss", positive=True)
    sd, cd = 2 * w / (1 + w**2), (1 - w**2) / (1 + w**2)
    T = ss * sd / (1 - ss * cd)  # tan of the atan
    tw = w  # tan(d/2)
    lhs = (1 - ss) / (1 + ss) * (tw + T) / (1 - tw * T)
    return sp.simplify(lhs - w) == 0


def extra_basis(i, eqo, exo):
    """outgoing equations (or Po) times known functions (the multiplier is not constant)."""
    if i == 11:
        # (Tr - O).n_S = 1 by the definition of S; on the variety S = D, so Q = (Tr - O).n_D - 1 vanishes there
        TO = (exo["Trx"] + exo["y"], exo["Try"])
        return [MK.dot(TO, MK.nv(exo["D"])) - 1]
    if i == 8:
        # U - U2 = n_F/s - l2 e_F - n_A/s - l e_A ((V - U2).n_F = 1/s, l2 = (U2 - V).e_F), l2 = u/s - Po/s:
        # the K - K0 tangency row carries Po Phi(e_F).n_X
        # and the (V - U2).n_F - 1/s residual E2 enters as s E2 Phi(n_F).n_X:
        # -E3 = s Phi(U - U2).n_X expands with these two functional multipliers
        X, F = exo["X"], exo["F"]
        return [
            S.qexpr(8, "o") * MK.dot(MK.Phi(MK.ev(F)), MK.nv(X)),
            eqo[2] * s * MK.dot(MK.Phi(MK.nv(F)), MK.nv(X)),
        ]
    return []


def row_adds(i, eqo, exo):
    """row j gets + add_j: an outgoing equation times a known function, so that the row compares like with like."""
    e_ = sp.pi / 2 - t
    if i == 7:
        # V7 = U + n_A/s + l e_A with l = (V6 - U).e_A, so V7 = V6 - E n_A, E = (V6 - U).n_A - 1/s (eqo[5]).
        # Rows 2 ((V - U2).n_F - 1/s) and 4 (c x + V.n_e - 1) are affine in V: row(V6) = row(V7) + E n_A.grad
        E, A, F = eqo[5], exo["A"], exo["F"]
        return {2: E * sp.cos(A - F), 4: E * sp.cos(A - e_)}
    return {}


def row_mults(i, exo):
    if i == 8:
        # middle.md: K - K0 tangent at X gives cos(a - X) + s l sin(a - X) = 1, so (s l - u1) sin(a - X) is a
        # combination (u1 = tan((a - X)/2), a - X = dl1 > 0, X = X1 under the mapping)
        return {3: sp.sin(exo["a"] - exo["X1"])}
    return {}


def fit(i, kv, mults=None, npts=None, scale=3e-4, seed=0):
    Mo, Zo, eqo, exo, comp = pieces(i)
    sig = sigma_of(i, exo)
    osub, isub = atoms_of(i)
    mults = mults or row_mults(i, exo)
    adds = row_adds(i, eqo, exo)
    pre = isub.pop("pre", {}) if isinstance(isub, dict) else {}
    rows = [
        (
            _fold(sp.sympify(e).subs(pre).subs(sig)).subs(isub).subs(osub)
            + _fold(sp.sympify(adds.get(j, 0)).subs(sig)).subs(osub)
        )
        * mults.get(j, 1)
        for j, e in enumerate(comp)
    ]
    basis = [_fold(sp.sympify(e).subs(sig)).subs(osub) for e in eqo] + [_fold(sp.sympify(S.qexpr(i, "o")).subs(sig))]
    basis += [_fold(sp.sympify(e).subs(sig)).subs(osub) for e in extra_basis(i, eqo, exo)]
    allx = rows + basis
    free = [z for z in Zo if z not in sig]
    syms = sorted(set().union(*[sp.sympify(e).free_symbols for e in allx]), key=str)
    fl = [sp.lambdify(syms, e, "mpmath") for e in allx]
    root = Mo.point(mpf(kv), i - 1)
    base = dict(zip(Zo, root))
    base[Mo.k] = mpf(kv)
    rng = np.random.default_rng(seed)
    R = []
    for _ in range(npts or len(basis) + 6):
        pt = dict(base)
        for z in free:
            pt[z] = base[z] + mpf(float(rng.normal() * scale))
        R.append([float(f(*[pt[x] for x in syms])) for f in fl])
    R = np.array(R)
    nr = len(rows)
    B = R[:, nr:]
    out = []
    for j in range(nr):
        sol, *_ = np.linalg.lstsq(B, R[:, j], rcond=None)
        out.append((j, np.round(sol, 9).tolist(), float(np.abs(B @ sol - R[:, j]).max()), float(np.abs(R[:, j]).max())))
    return out, rows, basis


def side_conditions(i, exo, Zo):
    """(name, expression in the outgoing unknowns, kind): the facts each substitution needs on the variety."""
    e_, Wn = sp.pi / 2 - t, sp.pi / 2 + t
    out = []
    if i == 6:
        # (T - O).e_D < 0 picks D among T's two tangent points (S = atan(TO_x/TO_y) + acos(1/|TO|)); TO_y > 0
        TO = (exo["y"], exo["h"])
        out += [("TO_y > 0", TO[1], "pos"), ("D - atan(TO) in (0, pi)", exo["D"] - sp.atan(TO[0] / TO[1]), "zero-pi")]
    if i == 7:
        out += [("D + F in (0, pi)", exo["D"] + exo["F"], "zero-pi"), ("G in [0, pi] (G = 2e - R)", exo["G"], "zero-pi")]
    if i == 8:
        out += [("sin(a - X1) > 0", sp.sin(exo["a"] - exo["X1"]), "pos")]
    if i == 9:
        out += [("C in (0, pi)", exo["C"], "zero-pi"), ("a in (0, pi)", exo["a"], "zero-pi")]
    if i == 11:
        out += [("D in (0, pi)", exo["D"], "zero-pi"), ("S in (0, pi)", exo["S"], "zero-pi")]
    return out


def ranges(i, sig):
    """every fold argument and side condition on the outgoing Krawczyk enclosure over the k* bracket."""
    from flint import arb

    o = i - 1
    Mo = S.mod(o)
    b = mpf(S.BR[i])
    k1, k2 = b, b + S.W7
    for _ in range(60):
        m = (k1 + k2) / 2
        v = S.sign_at(i, "o", m)
        if v < 0:
            k1 = m
        elif v > 0:
            k2 = m
        else:
            break
    kb, kma, K, z0 = Mo.krawczyk(k1, k2, o)
    Zo = tuple(Mo.compiled(o)["Z"])
    exo = Mo.system(o)[5]
    pi = arb.pi()
    res = {}
    items = [(f"fold {kd} {str(a)[:60]}", a, kd) for kd, a in FOLDS] + side_conditions(i, exo, Zo)
    for nm, ex, kd in items:
        v = Mo.A_(Mo._lam((Mo.k,) + Zo, sp.sympify(ex))(kb, *K))
        if kd == "half":
            ok = bool(v.abs_upper() < (pi / 2).lower())
        elif kd == "zero-pi":
            ok = bool(v > 0 and v < pi)
        else:
            ok = bool(v > 0)
        res[nm] = [ok, v.str(6)]
    return res


def _quick_zero(r):
    r = sp.sympify(r)
    if r == 0:
        return "structural"
    if sp.expand(r) == 0:
        return "expand"
    if sp.expand(sp.expand_trig(sp.expand(r))) == 0:
        return "expand_trig"
    return None


def prove(i, kv=None, out="mid4_ident.json"):
    """fit at two k, round the multipliers (must be integers), prove each row exactly; checkpoint per row."""
    import os

    res = json.load(open(out)) if os.path.exists(out) else {}
    key = str(i)
    R = res.setdefault(key, {})
    FOLDS.clear()
    kv = kv or mp.nstr(mpf(S.BR[i]) + mpf("5e-8"), 20)
    kv2 = mp.nstr(mpf(S.BR[i]) + mpf("3e-3"), 20)
    f1, rows, basis = fit(i, kv)
    f2, *_ = fit(i, kv2)
    for (j, l1, e1, sc1), (_, l2, e2, sc2) in zip(f1, f2):
        if R.get(f"row {j}", {}).get("ok"):
            continue
        lam = [round(x) for x in l1]
        intok = all(abs(x - y) < 1e-6 for x, y in zip(l1, lam)) and all(abs(x - y) < 1e-6 for x, y in zip(l2, lam))
        r = rows[j] - sum((lm * bb for lm, bb in zip(lam, basis) if lm), sp.Integer(0))
        how = _quick_zero(r) if intok else None
        if intok and how is None:
            how = "is_zero" if ES.is_zero(r) else None
        R[f"row {j}"] = {"lam": lam, "fit": [e1, e2], "ok": bool(intok and how), "how": how}
        json.dump(res, open(out, "w"), indent=1, default=str)
        print(i, j, R[f"row {j}"], flush=True)
    R["ranges"] = ranges(i, sigma_of(i))
    R["ok"] = all(v["ok"] for k_, v in R.items() if k_.startswith("row")) and all(v[0] for v in R["ranges"].values())
    if i == 7:
        R["half-angle identity"] = half_angle_identity()
        R["ok"] = R["ok"] and R["half-angle identity"]
    json.dump(res, open(out, "w"), indent=1, default=str)
    return R


def status(out="mid4_ident.json"):
    import os

    res = json.load(open(out)) if os.path.exists(out) else {}
    for i in range(6, 12):
        R = res.get(str(i), {})
        rows = {k_: v for k_, v in R.items() if k_.startswith("row")}
        done = sum(1 for v in rows.values() if v["ok"])
        bad = [k_ for k_, v in rows.items() if not v["ok"]]
        print(i, f"rows ok {done}/{len(rows)}", "bad", bad, "ranges", "ok" if all(v[0] for v in R.get("ranges", {}).values()) and R.get("ranges") else R.get("ranges"), "ALL OK" if R.get("ok") else "")


if __name__ == "__main__" and sys.argv[1:2] == ["status"]:
    status()
    sys.exit()

if __name__ == "__main__" and sys.argv[1:2] == ["prove"]:
    for i in map(int, sys.argv[2:]):
        prove(i)
    status()
    sys.exit()

if __name__ == "__main__":
    for i in map(int, sys.argv[1:]):
        for kv in (mp.nstr(mpf(S.BR[i]) + mpf("5e-8"), 20), mp.nstr(mpf(S.BR[i]) + mpf("3e-3"), 20)):
            out, *_ = fit(i, kv)
            for r in out:
                print(i, kv[:10], r, flush=True)
