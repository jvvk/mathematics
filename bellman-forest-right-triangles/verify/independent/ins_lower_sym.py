"""Claude: RT4 insert.md lower bound, tight family (both t late), over generic symbols. Atomic elements (each atom or
band, per normal P, Q, N) of ins_lower's measure, in direct_lower_sym's conventions (masses unscaled, normals
scaled: P (q, s^2), Q (-q, c^2), N (0, -1); rot(v, u); outward local coordinates, left x negated; down split Z left,
rest right). Angles and masses are free symbols; the derived ones are defined as in ins_kraw.system:
  W = pi/2 + t, e = pi/2 - t, L = W - r2, R = W - r1, a0 = W - F, P = W - I, C = 2e - G,
  j = (cos I - c M1)/s, Z = sin I - c M2 with (M1, M2) = sum dens (Iv(lo, hi, -t)) over the mu bands.
probe(): at a root (numeric), every atomic suffix with down and its nearest unit tangent e_X over the named angles."""

import math
import sys

import sympy as sp

t = sp.Symbol("t", positive=True)
A, F, G, I, r1, r2, X, Z1, Z2, D, p, J = sp.symbols(
    "A F G I r1 r2 X Z1 Z2 D p J", real=True
)
s, c = sp.sin(t), sp.cos(t)
q = s * c
W, e = sp.pi / 2 + t, sp.pi / 2 - t
L, R, a0, P, C = W - r2, W - r1, W - F, W - I, 2 * e - G
NRM = {"P": (q, s**2), "Q": (-q, c**2), "N": (sp.Integer(0), -sp.Integer(1))}
GEN = dict(t=t, A=A, F=F, G=G, I=I, r1=r1, r2=r2, X=X, Z1=Z1, Z2=Z2, D=D, p=p, J=J)


def rot(v, u):
    return (v[0] * sp.cos(u) + v[1] * sp.sin(u), -v[0] * sp.sin(u) + v[1] * sp.cos(u))


def band_int(v, u0, u1, rho):
    dS, dC = sp.sin(u1) - sp.sin(u0), sp.cos(u1) - sp.cos(u0)
    return (rho * (v[0] * dS - v[1] * dC), rho * (v[0] * dC + v[1] * dS))


def Iv(a0_, a1_, off):
    return (
        sp.cos(a0_ + off) - sp.cos(a1_ + off),
        sp.sin(a1_ + off) - sp.sin(a0_ + off),
    )


def angles(mode):
    """mode relations among the generic angles (ins_kraw.system): 13 Z2 = Z1; 15+ Z1 = D; 16 X = C; 17 Z2 = C."""
    sub = {}
    if mode == 13:
        sub[Z2] = Z1
    if mode >= 15:
        sub[Z1] = D
    if mode == 16:
        sub[X] = C
    if mode == 17:
        sub[Z2] = C
    return sub


def measure(mode):
    """atoms (tag, u, mass) and bands (tag, u0, u1, density) in rotation u; j and Z as defined."""
    zb, xb = 14 <= mode <= 17, mode <= 15
    mu = [("PL", P, L, 1 / s), ("Ra", R, a0, 1 / s)]
    if zb:
        mu.append(("ZZ", Z1, Z2, sp.Integer(1)))
    if xb:
        mu.append(("XC", X, C, sp.Integer(1)))
    M1 = sum((d * Iv(lo, hi, -t)[0] for _, lo, hi, d in mu), sp.Integer(0))
    M2 = sum((d * Iv(lo, hi, -t)[1] for _, lo, hi, d in mu), sp.Integer(0))
    j = (sp.cos(I) - c * M1) / s
    Zd = sp.sin(I) - c * M2
    atoms = [("p0", sp.Integer(0), p), ("j", sp.pi + t, j), ("J", sp.pi / 2 + t, J)]
    bands = [(tg, sp.pi + lo, sp.pi + hi, d) for tg, lo, hi, d in mu]
    bands.append(("xi1", sp.pi - r2, sp.pi - r1, sp.Integer(1)))
    if zb:
        bands.append(("xis", sp.pi - (W - Z1), sp.pi - (W - Z2), -s))
    sub = angles(mode)
    f = lambda x: sp.sympify(x).subs(sub)
    return (
        [(tg, f(u), f(m)) for tg, u, m in atoms],
        [(tg, f(a), f(b), f(d)) for tg, a, b, d in bands],
        f(Zd),
    )


def elements(mode):
    atoms, bands, Zd = measure(mode)
    els = []
    for tg, u, m in atoms:
        for nn, v in NRM.items():
            els.append(
                dict(
                    kind="atom",
                    tag=tg + nn,
                    u0=u,
                    u1=u,
                    vec=(m * rot(v, u)[0], m * rot(v, u)[1]),
                    v=v,
                )
            )
    for tg, u0, u1, d in bands:
        for nn, v in NRM.items():
            els.append(
                dict(
                    kind="band",
                    tag=tg + nn,
                    u0=u0,
                    u1=u1,
                    vec=band_int(v, u0, u1, d),
                    v=v,
                    rho=d,
                )
            )
    return els, Zd


def lists_at(mode, num):
    """numeric sides and order at a point num: {symbol: value}."""
    els, Zd = elements(mode)
    N = lambda x: float(sp.N(sp.sympify(x).subs(num), 30))
    side_l, down = {"L": [], "R": []}, []
    for el in els:
        us = [el["u0"]] if el["kind"] == "atom" else [el["u0"], el["u1"]]
        sd, angs = None, []
        for uu in us:
            x, y = [N(w) for w in rot(el["v"], uu)]
            if abs(x) < 1e-25:
                sd = "down"
                break
            s_ = "R" if x > 0 else "L"
            assert sd in (None, s_), ("band crosses", el["tag"])
            sd = s_
            angs.append(math.atan2(-x if s_ == "L" else x, y))
        if sd == "down":
            down.append(el)
        else:
            side_l[sd].append((min(angs), max(angs), el))
    for sd in side_l:
        side_l[sd].sort(key=lambda z: (z[0], z[1]))
    return side_l, down, Zd


def suffix(side, lst, i, down, Zd):
    Sx = sum(
        ((-el["vec"][0]) if side == "L" else el["vec"][0] for _, _, el in lst[i:]),
        sp.Integer(0),
    )
    Sy = sum((el["vec"][1] for _, _, el in lst[i:]), sp.Integer(0))
    dtot = sum((-el["vec"][1] for el in down), sp.Integer(0))
    share = Zd if side == "L" else dtot - Zd
    return Sx, Sy - share


def root_point(mode, kf):
    """the generic symbols at the ins_cons root."""
    from mpmath import mpf

    import ins_cons as IC

    S, sol = IC.solve_mode(mpf(kf), mode)
    num = {t: sp.Float(str(sp.atan(sp.Float(str(kf), 40)).evalf(40)), 40)}
    for nm in ("A", "F", "G", "I", "r1", "r2", "D", "p", "J"):
        num[GEN[nm]] = sp.Float(str(S[nm]), 40)
    for nm in ("X", "Z1", "Z2"):
        if S.get(nm) is not None:
            num[GEN[nm]] = sp.Float(str(S[nm]), 40)
    return num, S


NAMED = (
    "A",
    "F",
    "G",
    "I",
    "r1",
    "r2",
    "X",
    "Z1",
    "Z2",
    "D",
    "L",
    "R",
    "a0",
    "P",
    "C",
    "B0",
    "e",
    "t",
    "W",
)


def probe(mode, kf):
    num, S = root_point(mode, kf)
    side_l, down, Zd = lists_at(mode, num)
    N = lambda x: float(sp.N(sp.sympify(x).subs(num), 30))
    angs = {nm: float(S[nm]) for nm in NAMED if nm in S and S[nm] is not None}
    angs.update(e=N(e), t=N(t), W=N(W))
    out = []
    for sd, lst in side_l.items():
        for i, (a_, b_, el) in enumerate(lst):
            Sx, Sy = suffix(sd, lst, i, down, Zd)
            x, y = N(Sx), N(Sy)
            nr = math.hypot(x, y)
            ph = math.atan2(-y, x)  # e_phi = (cos phi, -sin phi)
            near = min(angs, key=lambda nm: abs(angs[nm] - ph))
            out.append(
                (
                    sd,
                    i,
                    el["tag"],
                    round(a_, 5),
                    round(b_, 5),
                    f"{nr - 1:.2e}",
                    f"phi={ph:.6f}",
                    near if abs(angs[near] - ph) < 1e-12 else "-",
                )
            )
    return out


if __name__ == "__main__" and sys.argv[1:2] != ["prove"]:
    from mpmath import mp, mpf

    import ins_cons as IC

    for md in [int(x) for x in sys.argv[1:]] or range(12, 19):
        lo, hi = map(mpf, IC.RANGES[md])
        for row in probe(md, mp.nstr((lo + hi) / 2, 20)):
            print(md, *row, flush=True)


# ------------------------------------------------------------------ exact identities (generic symbols)
def zero(ex):
    """exact zero test: expand_trig to sines and cosines of the atomic symbols, then the rational half-angle
    substitution sin x = 2w/(1 + w^2), cos x = (1 - w^2)/(1 + w^2) for each, and the numerator must expand to 0."""
    ex = sp.expand(sp.expand_trig(sp.sympify(ex)))
    if ex == 0:
        return True
    rep = {}
    for x_ in sorted(ex.free_symbols, key=str):
        w = sp.Symbol("w_" + str(x_))
        rep[sp.sin(x_)] = 2 * w / (1 + w**2)
        rep[sp.cos(x_)] = (1 - w**2) / (1 + w**2)
    ex2 = ex.xreplace(rep)
    if any(isinstance(a, (sp.sin, sp.cos, sp.tan, sp.atan)) for a in sp.preorder_traversal(ex2)):
        return sp.simplify(ex) == 0
    num_, _ = sp.fraction(sp.together(ex2))
    return sp.expand(num_) == 0


ev_ = lambda a: (sp.cos(a), -sp.sin(a))
nv_ = lambda a: (sp.sin(a), sp.cos(a))


def side_lists(mode, kf):
    num, S = root_point(mode, kf)
    side_l, down, Zd = lists_at(mode, num)
    return num, side_l, down, Zd


def idx(lst, tag):
    return [i for i, (_, _, el) in enumerate(lst) if el["tag"] == tag][0]


def chord_lemma():
    """e_{beta+h} + (e_alpha - e_beta)/s = e_{alpha-h} when beta - alpha = ap = 2 atan(s sin h / (1 - s cos h))."""
    b_, h = sp.symbols("beta h", real=True)
    T = s * sp.sin(h) / (1 - s * sp.cos(h))
    cA, sA = (1 - T**2) / (1 + T**2), 2 * T / (1 + T**2)  # cos ap, sin ap
    ap = sp.Symbol("ap")
    al = b_ - ap
    res = []
    for comp in (0, 1):
        r = ev_(b_ + h)[comp] + (ev_(al)[comp] - ev_(b_)[comp]) / s - ev_(al - h)[comp]
        r = sp.expand(sp.expand_trig(r)).subs({sp.cos(ap): cA, sp.sin(ap): sA})
        res.append(zero(sp.together(r)))
    return all(res)


def prove(mode, kf):
    num, sl, down, Zd = side_lists(mode, kf)
    Ls, Rs = sl["L"], sl["R"]
    sub = angles(mode)
    out = {}
    SL = lambda tag: suffix("L", Ls, idx(Ls, tag), down, Zd)
    SR = lambda tag: suffix("R", Rs, idx(Rs, tag), down, Zd)
    f = lambda x: sp.sympify(x).subs(sub)
    # (a) S_L(jP) = e_I by the definitions of j and Z
    S_ = SL("jP")
    out["L jP = e_I"] = all(zero(S_[i] - ev_(I)[i]) for i in (0, 1))
    # (b) S_L at the first of JN / XCP = e_A: equation (3) (<= 15), or z = z2, J = 2z (16-18)
    first = min((idx(Ls, tg) for tg in ("JN", "XCP") if any(el["tag"] == tg for _, _, el in Ls)))
    S_ = suffix("L", Ls, first, down, Zd)
    if mode <= 15:
        three = [f(ev_(A)[i] - ev_(F)[i] - (J * nv_(e)[i] + s * (ev_(W - C)[i] - ev_(W - X)[i]))) for i in (0, 1)]
        out["L first = e_A (three)"] = all(zero(S_[i] - ev_(A)[i] + three[i]) for i in (0, 1))
    else:
        rep = {F: 2 * e - A, J: 2 * sp.sin(e - A)}
        out["L JN = e_A (z = z2, J = 2z)"] = all(zero((S_[i] - ev_(A)[i]).subs(rep)) for i in (0, 1))
    # (c) full left sum = top = e_A + p (q, c^2) (with (b)): S_L(p0Q) - S_L(first) = p (q, c^2)
    S0, S1 = SL("p0Q"), S_
    out["L full = top"] = zero(S0[0] - S1[0] - p * q) and zero(S0[1] - S1[1] - p * c**2)
    # (h) zero-sum: full right = mirror of full left
    SRf = suffix("R", Rs, 0, down, Zd)
    out["R full = mirror L full"] = zero(SRf[0] - S0[0]) and zero(SRf[1] + S0[1])
    # (e) S_R(p0P) - S_R(xi1Q) = p s n_e = e_C - e_G by p = 2 sin(G - e)/s
    Sp, Sx = SR("p0P"), SR("xi1Q")
    out["R p0P - xiQ = e_C - e_G (p)"] = all(
        zero(((Sp[i] - Sx[i]) - (ev_(C)[i] - ev_(G)[i])).subs(p, 2 * sp.sin(G - e) / s)) for i in (0, 1))
    # (g) mode 12: S_R(PLN) = e_D by the chord equation e_D - e_X = ((e_P - e_L) + (e_R - e_a0))/s
    if mode == 12:
        S_ = SR("PLN")
        ch = [ev_(D)[i] - ev_(X)[i] - ((ev_(P)[i] - ev_(L)[i]) + (ev_(R)[i] - ev_(a0)[i])) / s for i in (0, 1)]
        S2 = SR("p0P")  # = e_C by (e) and (d)
        out["R PLN - p0P = e_D - e_C (chord eq 12)"] = all(
            zero(S_[i] - S2[i] - (ev_(D)[i] - ev_(C)[i]) + ch[i]) for i in (0, 1))
    # (d) S_R(xi1Q) = e_G by eq0 and eqG: fit constant multipliers numerically, then verify
    zb, xb = 14 <= mode <= 17, mode <= 15
    nxi = Iv(r1, r2, 0)
    if zb:
        nxi = (nxi[0] - s * Iv(W - Z2, W - Z1, 0)[0], nxi[1] - s * Iv(W - Z2, W - Z1, 0)[1])
    atoms, bands, _ = measure(mode)
    jj = [m for tg, u, m in atoms if tg == "j"][0]
    eq0 = f(p + s * J + c * jj - Zd + nxi[1] - sp.sin(G))
    eqG = f(sp.cos(G) - c * J - nxi[0])
    res = [f(Sx[i] - ev_(G)[i]) for i in (0, 1)]
    N = lambda x: float(sp.N(sp.sympify(x).subs(num), 30))
    ok = True
    import numpy as np

    pts = []
    for r_ in range(3):
        pt = {kk: vv + sp.Float(str(0.013 * (r_ + 1) * ((hash(str(kk)) % 5) - 2)), 30) for kk, vv in num.items()}
        pts.append(pt)
    for i in (0, 1):
        Mx = np.array([[float(sp.N(eq0.subs(pt), 25)), float(sp.N(eqG.subs(pt), 25))] for pt in pts])
        bv = np.array([float(sp.N(res[i].subs(pt), 25)) for pt in pts])
        lam, *_ = np.linalg.lstsq(Mx, bv, rcond=None)
        lam = [int(round(x)) for x in lam]
        ok = ok and zero(res[i] - lam[0] * eq0 - lam[1] * eqG)
        out[f"R xiQ = e_G comp {i} mult"] = lam
    out["R xiQ = e_G (eq0, eqG)"] = ok
    return out


if __name__ == "__main__" and sys.argv[1:2] == ["prove"]:
    import json
    import os

    from mpmath import mp, mpf

    import ins_cons as IC

    OUT = "ins_lower_sym.json"
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    if "chord" not in res:
        res["chord"] = chord_lemma()
        print("chord", res["chord"], flush=True)
    for md in [int(x) for x in sys.argv[2:]] or range(12, 19):
        if str(md) in res:
            continue
        lo, hi = map(mpf, IC.RANGES[md])
        res[str(md)] = prove(md, mp.nstr((lo + hi) / 2, 20))
        json.dump(res, open(OUT, "w"), indent=1)
        print(md, res[str(md)], flush=True)
