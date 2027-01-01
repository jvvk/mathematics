"""Claude: RT4 insert.md escape (modes 12-18), own code on direct_escape's interpolation routines, as mid4_escape.
Global scaled coordinates; right half as built, left half mirrored (local angle v -> global -v; local point (x, y)
-> (-x, y), so the left unit arc about Em = (-x, 0) is the arc about E = (x, 0)). Faces over [-pi, pi):
  E' [-pi, -I], U2 arc [-I, -r2] (12-14), unit arc about E [-r2, -r1] (r2 = I from 15, r1 = F from 17),
  U3 arc [-r1, -F] (12-16), V [-F, -A], T [-A, B0], Tr [B0, D], K0 [D, Z1] (12: [D, X]; 13, 14 only),
  B* arc [Z1, Z2] (14-17; Z1 = D from 15, Z2 = C in 17), K1 [Z2, X] (13-15; 16: [Z2, C]), BV arc [X, C] (12-15),
  Y [C, G], E [G, pi]. Faces of zero width by an equation of the mode are left out.
Rows (value identically 1, proved in ins_escape_sym) and marks (value 1 at one u) are listed in covered()."""

import inspect

from flint import arb

import direct_escape as DE

PI = DE.PI


def faces(g, mode):
    s = g["s"]
    T = (arb(0), g["h"])
    E = (g["x"], arb(0))
    Ep = (-g["y"], arb(0))
    Y = (g["Yx"], g["Yy"])
    V = (-g["Vx"], g["Vy"])
    Tr = (g["Trx"], g["Try"])
    A, F, I, r1, r2, D, C, G, B0 = (
        g[n] for n in ("A", "F", "I", "r1", "r2", "D", "C", "G", "B0")
    )
    out = [(-PI, -I, "E'", "pt", Ep)]
    if mode <= 14:
        out.append((-I, -r2, "U2", "arc", ((-g["U2x"], g["U2y"]), 1 / s)))
        out.append((-r2, -r1, "unit", "arc", (E, arb(1))))
    elif mode <= 16:
        out.append((-I, -r1, "unit", "arc", (E, arb(1))))
    else:
        out.append((-I, -F, "unit", "arc", (E, arb(1))))
    if mode <= 16:
        out.append((-r1, -F, "U3", "arc", ((-g["U3x"], g["U3y"]), 1 / s)))
    out.append((-F, -A, "V", "pt", V))
    out.append((-A, B0, "T", "pt", T))
    if mode == 18:
        out.append((B0, C, "Tr", "pt", Tr))
    else:
        out.append((B0, D, "Tr", "pt", Tr))
        K0 = (g["K0x"], g["K0y"])
        K1 = (g["K1x"], g["K1y"])
        Bs = ((g["Bsx"], g["Bsy"]), 1 - s)
        if mode == 12:
            out.append((D, g["X"], "K0", "pt", K0))
        elif mode == 13:
            out.append((D, g["Z1"], "K0", "pt", K0))
            out.append((g["Z1"], g["X"], "K1", "pt", K1))
        else:
            if mode == 14:
                out.append((D, g["Z1"], "K0", "pt", K0))
            z1 = g["Z1"] if mode == 14 else D
            z2 = C if mode == 17 else g["Z2"]
            out.append((z1, z2, "B*", "arc", Bs))
            if mode <= 15:
                out.append((z2, g["X"], "K1", "pt", K1))
            elif mode == 16:
                out.append((z2, C, "K1", "pt", K1))
        if mode <= 15:
            out.append((g["X"], C, "BV", "arc", ((g["BVx"], g["BVy"]), arb(1))))
    out.append((C, G, "Y", "pt", Y))
    out.append((G, PI, "E", "pt", E))
    return out


THRESH = 1  # control: a stronger claim must fail

for _nm in (
    "red",
    "owner",
    "contrib",
    "G_at",
    "events",
    "classify",
    "point_set",
    "neighbours",
    "f_val",
    "gap_ok",
    "gap_split",
    "event_ties",
    "escape",
):
    exec(inspect.getsource(getattr(DE, _nm)), globals())
Soft = DE.Soft
normals = DE.normals


def rows_of(mode):
    """(P, Q, N) element triples whose value is identically 1, and the arc giving the row's u-range."""
    r = [(("E", "E", "unit"), "unit")]
    if mode <= 14:
        r.append((("U2", "E'", "K0"), "U2"))
    if 14 <= mode <= 17:
        r.append((("unit", "E'", "B*"), "B*"))
    if mode <= 16:
        r.append((("U3", "E'", "K0" if mode == 12 else "K1"), "U3"))
    if mode <= 15:
        r.append((("V", "E'", "BV"), "BV"))
    return r


def excess_of(mode):
    """rows with value >= 1, not = 1 (the right endpoint twice, N on a 1/s arc next to the unit arc): value - 1 =
    (1/s - 1)(1 - cos h) + b sin h with h the angle from the common tangent (ins_escape_sym.excess), >= 0 for
    b >= 0 and 0 <= h <= pi. Entries: (triple, arc, b)."""
    r = []
    if mode <= 14:
        r.append((("E", "E", "U2"), "U2", "b2"))
    if mode <= 16:
        r.append((("E", "E", "U3"), "U3", "b1"))
    return r


def frows(g, mode):
    """(triple (P, Q, N), phi0, phi1, label) or (None, None, None, failure). N on a point of the right half, P on
    E' or on the unit arc (about E; its point at the N direction phi lies on the arc for L <= phi <= R).
      X1 (12-14) (E', E', K0), phi in [D, P], h = P - phi, w = v2, k = 1: needs v2 >= tan((P - D)/2);
      X2 (12-14) (unit, E', K0), phi in [L, min(Zend, R)], h = phi - L, w = s b2, k = 1 - s (Zend: X in 12, Z1):
         12: s b2 = (1 - s) tan Hh (definition), hmax <= R - L = 2 Hh; 14: s b2 = (1 - s) u0 (equation), hmax <=
         Z1 - L = 2 atan u0 (definition); 13: tested;
      X3 (13-16) (unit, E', K1), phi in [max(L, Zs), R], h = R - phi, w = s b1, k = 1 - s (Zs: Z1 in 13, Z2):
         14-16: s b1 = (1 - s) u (equation), hmax <= R - Z2 = 2 atan u (definition); 13: tested;
      X4 (15-17) (unit, E', Tr), phi in [P, D], h = D - phi, w = (K0 - Tr).e_D, k = 1 - s: tested."""
    out = []
    s = g["s"]
    D, P, L, R = g["D"], g["P"], g["L"], g["R"]
    th = lambda v: (v / 2).tan()
    if mode <= 14:
        if not (g["v2"] - th(P - D) >= 0 and (P - D >= 0 or "P-D" in g.get("_nonneg", ()))):
            out.append((None, None, None, "X1 v2 < tan((P - D)/2)"))
        else:
            out.append((("E'", "E'", "K0"), D, P, "X1"))
        # P's point at N direction phi is on the unit arc iff L <= phi <= R (L = W - r2, R = W - r1)
        if mode == 12:
            hi = R  # s b2 = (1 - s) tan Hh, hmax = R - L = 2 Hh
        else:
            hi = g["Z1"]
            if not (hi <= R):
                out.append((None, None, None, "X2 Z1 > R"))
                hi = None
            elif mode == 13 and not ((s * g["b2"] - (1 - s) * th(hi - L) >= 0) or g.get("Po14_ok", False)):
                out.append((None, None, None, "X2 s b2 < (1 - s) tan(hmax/2)"))
                hi = None
        if hi is not None:
            out.append((("unit", "E'", "K0"), L, hi, "X2"))
    if 13 <= mode <= 16:
        lo = g["Z1"] if mode == 13 else g["Z2"]
        if not (lo >= L):
            out.append((None, None, None, "X3 Zs < L"))
        # flag X3_13_ok (switch-14 window): this quantity is decreasing there (ins_switch.AUX_O) and vanishes at k*
        elif mode == 13 and not (s * g["b1"] - (1 - s) * th(R - lo) >= 0 or g.get("X3_13_ok", False)):
            out.append((None, None, None, "X3 s b1 < (1 - s) tan(hmax/2)"))
        else:
            out.append((("unit", "E'", "K1"), lo, R, "X3"))
    if mode == 16:
        # X5 (16) (V, E', K1), phi in [a0, C], h = phi - a0, w = v2, k = 1: needs v2 >= tan((C - a0)/2) (= u, X = C)
        a0, C = g["a0"], g["C"]
        if not (
            (g["v2"] - th(C - a0) >= 0 or g.get("Pn16_ok", False))
            and (C - a0 >= 0 or "C-a0" in g.get("_nonneg", ()))
        ):
            out.append((None, None, None, "X5 v2 < tan((C - a0)/2)"))
        else:
            out.append((("V", "E'", "K1"), a0, C, "X5"))
    if 15 <= mode <= 18:
        # X4 (15-18) (unit, E', Tr), phi in [P, D], h = D - phi: Tr = K0 - w e_D + nu n_D, K0 = B* + (1 - s) n_D,
        # value - 1 = sin h (w - (1 - s) tan(h/2)) + nu cos h; nu = (Tr - K0).n_D = 0 by an equation through 17,
        # = Pn18 >= 0 in 18 (relax flag Pn18_ok in its window); D - P >= 0 (= sign of Pn15, flag Pn15_ok)
        D_ = D
        w = (g["K0x"] - g["Trx"]) * D_.cos() - (g["K0y"] - g["Try"]) * D_.sin()
        okDP = D_ - P >= 0 or g.get("Pn15_ok", False)
        oknu = True
        nu = arb(0)
        if mode == 18:
            nu = (g["Trx"] - g["K0x"]) * D_.sin() + (g["Try"] - g["K0y"]) * D_.cos()
            oknu = (nu >= 0 or g.get("Pn18_ok", False)) and (D_ - P < PI / 2)
        # value - 1 = f(h) = w sin h + (nu + 1 - s) cos h - (1 - s) (sin h tan(h/2) = 1 - cos h; nu = 0 through 17).
        # On [0, H], H = |D - P| < pi/2: f'' = -(w sin h + (nu + 1 - s) cos h) = -(f + 1 - s) < 0 wherever f > -(1 - s);
        # the sinusoid w sin h + (nu + 1 - s) cos h is positive at h = 0 (nu + 1 - s > 0) and at H (f(H) >= 0), so on
        # all of [0, H] (span < pi): f is concave there and f >= min(f(0), f(H)) = min(nu, f(H)) >= 0
        H_ = abs(D_ - P)
        nu_ = nu if mode == 18 else arb(0)
        fH = w * H_.sin() + (nu_ + 1 - s) * H_.cos() - (1 - s)
        okX4 = (w - (1 - s) * th(H_) >= 0) or (fH >= 0 and H_ < PI / 2 and nu_ + 1 - s > 0)
        if not (okX4 and okDP and oknu and D_ <= R):
            out.append((None, None, None, "X4 condition"))
        else:
            out.append((("unit", "E'", "Tr"), P, D_, "X4"))
    if mode == 18:
        # X6 (18) (unit, E', Y), phi in [D, R], h = D - phi = -eta: Y = Tr + l e_D (equations (Y - Tr).n_C = 0 and
        # D = C), so Y = K0 - (w - l) e_D + nu n_D and X4's identity gives value - 1 = sin eta (l - w - (1 - s)
        # tan(eta/2)) + nu cos eta; needs l - w >= (1 - s) tan((R - D)/2), nu >= 0 (as X4), 0 <= R - D < pi/2
        D_ = D
        w = (g["K0x"] - g["Trx"]) * D_.cos() - (g["K0y"] - g["Try"]) * D_.sin()
        l = (g["Yx"] - g["Trx"]) * D_.cos() - (g["Yy"] - g["Try"]) * D_.sin()
        nu = (g["Trx"] - g["K0x"]) * D_.sin() + (g["Try"] - g["K0y"]) * D_.cos()
        if not (
            l - w - (1 - s) * th(R - D_) >= 0
            and (nu >= 0 or g.get("Pn18_ok", False))
            and R - D_ >= 0
            and R - D_ < PI / 2
            and D_ - L >= 0
        ):
            out.append((None, None, None, "X6 condition"))
        else:
            out.append((("unit", "E'", "Y"), D_, R, "X6"))
    return out


def covered(g, mode):
    pts, arcinfo, fs = point_set(g, mode)
    N3 = normals(g)
    rows = []
    for els, Xn, bn in [(a, b, None) for a, b in rows_of(mode)] + excess_of(mode):
        # g["_nonneg"]: names known >= 0 on the part of the box past k* (switch window, by an identity in
        # ins_switch.NONNEG_N); the box enclosure may straddle 0 only through the k < k* part
        if bn is not None and not (g[bn] >= 0) and bn not in g.get("_nonneg", ()):
            rows.append((None, None, None, None, f"excess {bn} < 0"))
            continue
        i = els.index(Xn)
        p0, p1, _, _ = arcinfo[Xn]
        al = N3[i][0]
        u0, u1 = p0 - al, p1 - al
        sh = red(u0 - PI) + PI - u0
        u0, u1 = u0 + sh, u1 + sh
        ties = []
        for end, uu in (("0", u0), ("1", u1)):
            tie = [{nm} for nm in els]
            tie[i] = neighbours(fs, Xn, end)
            for jj, nm in enumerate(els):
                if jj != i and nm in arcinfo:  # a second arc: its point at this row end's direction
                    (cx, cy), rr = arcinfo[nm][2], arcinfo[nm][3]
                    ph = N3[jj][0] + uu
                    key = f"{nm}@{Xn}{end}"
                    pts[key] = (cx + rr * ph.sin(), cy + rr * ph.cos())
                    tie[jj] = {key}
            ties.append(tie)
        rows.append((u0, u1, ties[0], ties[1], ("row " if bn is None else "excess ") + ",".join(els)))
    # excess rows over a range of N directions phi (u = phi - pi), value - 1 = sin h (w - k tan(h/2)) >= 0 for
    # 0 <= h <= hmax < pi, w >= k tan(hmax/2) (ins_escape_sym.frows). Arc points at the row ends are named.
    for tri, ph0, ph1, why in frows(g, mode):
        if ph0 is None:
            rows.append((None, None, None, None, why))
            continue
        if not (ph1 - ph0 >= 0):
            continue
        u0, u1 = ph0 - PI, ph1 - PI
        sh = red(u0 - PI) + PI - u0
        u0, u1 = u0 + sh, u1 + sh
        ties = []
        for end, uu in (("0", u0), ("1", u1)):
            tie = []
            for jj, nm in enumerate(tri):
                if nm in arcinfo:
                    (cx, cy), rr = arcinfo[nm][2], arcinfo[nm][3]
                    phj = N3[jj][0] + uu
                    key = f"{nm}@{why}{end}"
                    pts[key] = (cx + rr * phj.sin(), cy + rr * phj.cos())
                    tie.append({key})
                else:
                    tie.append({nm})
            ties.append(tie)
        if why == "X5":
            # at phi = C (end 1) Y and K1 give N the same value: (Y - K1).n_C = 0 is a mode 16 equation
            ties[1][2] = ties[1][2] | {"Y"}
        rows.append((u0, u1, ties[0], ties[1], "frow " + why))
    bottom = {"E", "E'"}
    marks = [
        (arb(0), [{"Y"}, {"T"}, bottom], "u=0"),
        (PI + g["t"], [{"E'"}, bottom, {"Tr"}], "u=pi+t"),
        (PI / 2 + g["t"], [bottom, {"E"}, {"V"}], "u=pi/2+t"),
    ]
    # mode 13, near switch 14: N normal at Z1 (K0 / K1 boundary), P on the unit arc, Q on E'. With h = Z1 - L =
    # 2 atan u0 the value is s + (1 - s) cos h + s b2 sin h, so value - 1 = sin h (s b2 - (1 - s) u0)
    # (ins_escape_sym.mode13_mark): >= 0 while Po14 = (1 - s) u0 - s b2 <= 0 (on the box, or by the switch-14 sign in
    # its window: relax flag Po14_ok)
    if mode == 13:
        Po14 = (1 - g["s"]) * g["u0"] - g["s"] * g["b2"]
        if Po14 <= 0 or g.get("Po14_ok", False):
            u = g["Z1"] + PI
            ph = N3[0][0] + u
            pts["unit@Z1"] = (g["x"] + ph.sin(), ph.cos())
            p0, p1 = arcinfo["unit"][0], arcinfo["unit"][1]
            if (red(ph) >= p0) and (red(ph) <= p1):
                marks.append((u, [{"unit@Z1"}, {"E'"}, {"K0", "K1"}], "u=Z1+pi"))
    return rows, marks, pts, N3, fs


def escape_point(kf, mode):
    from mpmath import mpf

    import ins_kraw as IK

    kb, kma, K, z0 = IK.krawczyk(mpf(kf), mpf(kf), mode)
    C = IK.compiled(mode)
    return {nm: IK.A_(f(kma, *K)) for nm, f in C["extra"].items()}


if __name__ == "__main__":
    import sys

    from mpmath import mp, mpf

    import ins_cons as IC

    args = sys.argv[1:]
    if args[:1] == ["map"]:
        md = int(args[1])
        lo, hi = map(mpf, IC.RANGES[md])
        g = escape_point(mp.nstr((lo + hi) / 2, 20), md)
        for r in classify(g, md, 9):
            print(f"{r[0]:.6f} {r[1]:.6f} {r[2]} min {r[3]:.3e} max|.| {r[4]:.3e}")
    else:
        for md in [int(x) for x in args] or range(12, 19):
            lo, hi = map(mpf, IC.RANGES[md])
            for kf in [
                lo + (hi - lo) * f for f in (mpf("0.01"), mpf("0.5"), mpf("0.99"))
            ]:
                g = escape_point(mp.nstr(kf, 20), md)
                print(md, mp.nstr(kf, 10), escape(g, md), flush=True)
