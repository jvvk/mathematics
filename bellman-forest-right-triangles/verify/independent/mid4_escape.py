"""Claude: RT4 middle.md escape (direct motions), modes 6..11, own code on direct_escape's interpolation routines.
Global scaled coordinates; right half as built, left half mirrored (local angle v -> global -v). Faces over [-pi, pi):
  E' [-pi, -I] (mode 6: [-pi, -F]), U2 arc [-I, -F] (7-11), V [-F, -A], U arc [-A, -H] (6-8),
  T [-H, S] (9: [-A, S]; 10, 11: T [-A, B0], Tr [B0, S], 11: Tr [B0, D]), O arc [S, D] (6-10),
  K0 [D, X] (7-11), BV arc [X, X1] (8-11), K [X1, C] (6: [D, C], 7: [X, C]; empty from 9), Y [C, G], E [G, pi].
Identity rows (text relation (4), value (R + s Phi L + B_y).n_v with Q on the left endpoint O; proved in
mid4_escape_sym): (E', E', O) on [S, D], (U2, E', K0) on [P, a0], (V, E', BV) on [X, X1], (U, E', K) on [a, b].
Dominance (modes 6-8, the L circle comparison of direct.md): N on the U arc is >= the identity row (E', E, L) with
L = (s^2 y - c^2 x, -q(x + y)) local, radius 1, since (U - L).n_v + 1/s - 1 >= 0 on [H, A] (checked by subdivision).
Marks: u = 0 (Y, T, bottom), u = pi + t (O, bottom, T_r), u = pi/2 + t (bottom, E, V) (mid4_escape_sym).
Everything else by the sine interpolation of direct_escape with fixed triples at both ends."""

import inspect

from flint import arb

import direct_escape as DE

PI = DE.PI


def faces(g, mode):
    T = (arb(0), g["h"])
    E = (g["x"], arb(0))
    Ep = (-g["y"], arb(0))
    K = (g["Kx"], g["Ky"])
    Y = (g["Yx"], g["Yy"])
    V = (-g["Vx"], g["Vy"])
    O = ((-g["y"], arb(0)), arb(1))
    s = g["s"]
    A, H, F, I, S, D, X, X1, C, G = (
        g[n] for n in ["A", "H", "F", "I", "S", "D", "X", "X1", "C", "G"]
    )
    out = []
    if mode == 6:
        out.append((-PI, -F, "E'", "pt", Ep))
    else:
        out.append((-PI, -I, "E'", "pt", Ep))
        out.append((-I, -F, "U2", "arc", ((-g["U2x"], g["U2y"]), 1 / s)))
    if mode <= 8:
        out.append((-F, -A, "V", "pt", V))
        out.append((-A, -H, "U", "arc", ((-g["Ux"], g["Uy"]), 1 / s)))
        top0 = -H
    else:
        out.append((-F, -A, "V", "pt", V))
        top0 = -A
    if mode >= 10:
        Tr = (g["Trx"], g["Try"])
        out.append((top0, g["B0"], "T", "pt", T))
        out.append((g["B0"], D if mode == 11 else S, "Tr", "pt", Tr))
    else:
        out.append((top0, S, "T", "pt", T))
    if mode <= 10:
        out.append((S, D, "O", "arc", O))
    if mode == 6:
        out.append((D, C, "K", "pt", K))
    else:
        K0 = (g["K0x"], g["K0y"])
        out.append((D, X, "K0", "pt", K0))
        if mode == 7:
            out.append((X, C, "K", "pt", K))
        else:
            out.append((X, X1, "BV", "arc", ((g["BVx"], g["BVy"]), arb(1))))
            if mode == 8:
                out.append((X1, C, "K", "pt", K))
    out.append((C, G, "Y", "pt", Y))
    out.append((G, PI, "E", "pt", E))
    return out


def rows_of(mode):
    r = [("E'", "E'", "O")] if mode <= 10 else []
    if mode >= 7:
        r.append(("U2", "E'", "K0"))
    if mode >= 8:
        r.append(("V", "E'", "BV"))
    if mode <= 8:
        r.append(("U", "E'", "K"))
    return r


THRESH = 1  # control: a stronger claim must fail


# direct_escape's generic routines, bound to this module's faces / covered / THRESH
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


def covered(g, mode):
    """rows: (u0, u1, tie0, tie1, label); marks: (u, tie, label)."""
    pts, arcinfo, fs = point_set(g, mode)
    N3 = normals(g)
    rows = []
    names = [f[2] for f in fs]
    for els in rows_of(mode):
        i = [jj for jj, nm in enumerate(els) if nm in arcinfo][0]
        Xn = els[i]
        p0, p1, _, _ = arcinfo[Xn]
        al = N3[i][0]
        u0, u1 = p0 - al, p1 - al
        sh = red(u0 - PI) + PI - u0
        u0, u1 = u0 + sh, u1 + sh
        ties = []
        for end in ("0", "1"):
            tie = [{nm} for nm in els]
            tie[i] = neighbours(fs, Xn, end)
            ties.append(tie)
        rows.append((u0, u1, ties[0], ties[1], "row " + ",".join(els)))
    # L circle dominance for N on the U arc (modes 6-8)
    if mode <= 8:
        p0, p1, CU, rU = arcinfo["U"]
        s, c, q, x, y = g["s"], g["c"], g["q"], g["x"], g["y"]
        CL = (
            -(s * s * y - c * c * x),
            -q * (x + y),
        )  # global (mirrored) L centre, radius 1
        dX, dY = CU[0] - CL[0], CU[1] - CL[1]
        ok = True
        n_ = 32
        for jj in range(n_):
            ph = (p0 + (p1 - p0) * jj / n_).union(p0 + (p1 - p0) * (jj + 1) / n_)
            if not (dX * ph.sin() + dY * ph.cos() + rU - 1 >= 0):
                ok = False
                break
        if not ok:
            rows.append((None, None, None, None, "L dominance"))
        else:
            al = N3[2][0]
            u0, u1 = p0 - al, p1 - al
            sh = red(u0 - PI) + PI - u0
            u0, u1 = u0 + sh, u1 + sh
            rows.append(
                (u0, u1, [{"E'"}, {"E"}, {"U"}], [{"E'"}, {"E"}, {"U"}], "dom U by L")
            )
    bottom = {"E", "E'"}
    top = {"Tr"} if mode >= 10 else {"T"}
    marks = [
        (arb(0), [{"Y"}, {"T"}, bottom], "u=0"),
        (PI + g["t"], [{"E'"}, bottom, top], "u=pi+t"),
        (PI / 2 + g["t"], [bottom, {"E"}, {"V"}], "u=pi/2+t"),
    ]
    # mode 7, near switch 8: N normal at X (K0 / K boundary), P on V, Q on E'. Value - 1 = (s l2 - u) sin(2 atan u)
    # = -Po8 sin(2 atan u) on the root (mid4_escape_sym.mode7_mark: value - 1 - that = s cos(2 atan u) times the
    # equation (V - U2).n_F = 1/s). >= 0 while u > 0 and Po8 = u - s l2 <= 0 (on the box, or by the switch-8 sign in
    # its window: relax flag Po8_ok)
    if mode == 7 and g["u"] > 0:
        Po8 = g["u"] - g["s"] * g["l2"]
        if Po8 <= 0 or g.get("Po8_ok", False):
            marks.append((g["X"] + PI, [{"V"}, {"E'"}, {"K0", "K"}], "u=X+pi"))
    # mode 11, near switch 11: N normal at D (Tr / K0 boundary, (K0 - Tr).n_D = 0 an equation), P and Q on E' = O.
    # Since s n_P + c n_Q = -n_N the value is (K0 - O).n_D, and value - 1 = (v2 - u) cos(I + D - t) by the
    # definitions (mid4_escape_sym.mode11_mark): >= 0 while cos(I + D - t) > 0 and Pn11 = v2 - u >= 0 (on the box,
    # or by the switch-11 sign in its window: relax flag Pn11_ok)
    if mode == 11 and (g["I"] + g["D"] - g["t"]).cos() > 0:
        if g["v2"] - g["u"] >= 0 or g.get("Pn11_ok", False):
            marks.append((g["D"] + PI, [{"E'"}, {"E'"}, {"Tr", "K0"}], "u=D+pi"))
    # mode 11, near switch 12: P and Q on E, N on the U2 arc (radius 1/s, mirrored centre U2'): since
    # s n_P + c n_Q = -n_N the value - 1 is (U2' - E).n_N + 1/s - 1 >= 1/s - 1 - |U2 - Em| (|U2' - E| = |U2 - Em|),
    # >= 0 while Po12 = |U2 - Em|^2 - (1/s - 1)^2 <= 0 (on the box, or by the switch-12 sign: flag Po12_ok)
    if mode == 11:
        s_ = g["s"]
        Po12 = (g["U2x"] + g["x"]) ** 2 + g["U2y"] ** 2 - (1 / s_ - 1) ** 2
        if Po12 <= 0 or g.get("Po12_ok", False):
            p0, p1, _, _ = arcinfo["U2"]
            al = N3[2][0]
            u0, u1 = p0 - al, p1 - al
            sh = red(u0 - PI) + PI - u0
            u0, u1 = u0 + sh, u1 + sh
            ties = [[{"E"}, {"E"}, neighbours(fs, "U2", end)] for end in ("0", "1")]
            rows.append((u0, u1, ties[0], ties[1], "dom E,E,U2 (Po12 <= 0)"))
    return rows, marks, pts, N3, fs


def escape_point(kf, mode):
    from mpmath import mpf

    import mid4_kraw as MK

    kb, kma, K, z0 = MK.krawczyk(mpf(kf), mpf(kf), mode)
    C = MK.compiled(mode)
    g = {nm: MK.A_(f(kma, *K)) for nm, f in C["extra"].items()}
    return g


if __name__ == "__main__":
    import sys

    from mpmath import mp, mpf

    import mid4_cons as MC

    for md in [int(x) for x in sys.argv[1:]] or range(6, 12):
        lo, hi = map(mpf, MC.RANGES[md])
        for kf in [lo + (hi - lo) * f for f in (mpf("0.01"), mpf("0.5"), mpf("0.99"))]:
            g = escape_point(mp.nstr(kf, 20), md)
            print(md, mp.nstr(kf, 10), escape(g, md), flush=True)
