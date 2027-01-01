"""Claude: rigorous escape (upper bound) of the middle.md paths on k-boxes, own code.
G(u) = sum over the scaled normals P, Q, N rotated by u of the path's support, bounded below by path points.
Normal diagram of the path (right half, mirrored): corners (T, F, E; top corners Zl, Zr) and arcs (M, L, A) on
normal ranges bounded by d, a, b, g, j, 0, pi (mid_escape_sym.FACES; each boundary is a tangency, proved exact).
1. Identity rows (mid_escape_sym.ROWS, one support on an arc, the arc point on the path because the normal stays in
   the arc's range, certified): G = 1 identically (sympy).
2. The rest of [0, 2 pi], cut at the rows and at the marks u = 0 and u = t + pi/2 (exact value 1, sympy; modes 2-7
   for the second): fixed triples of path points (vertices, arc end and mid points), pure sinusoids, value >= 1 at
   both ends of a piece shorter than pi (thin_escape.gap_ok, with subdivision). An end is strict, or exact: a row end
   (the row's own triple, any face partner across the boundary: equal support by the tangency) or a mark.
The path is symmetric in the vertical axis, so the reflected triangle needs no separate check."""

from flint import arb, ctx

import mid_escape_sym as SYM
import thin_escape as TE

ctx.prec = 160
PI = arb.pi()


RELAX: set = set()
NEAR = {1: [(lambda g: g["t"] + PI / 2, {0: {"E", "E'"}, 1: {"E"}, 2: {"F'"}})],
        4: [(lambda g: g["g"] + g["t"], {0: {"E"}, 1: {"F", "E"}, 2: {"F'"}})],
        3: [(lambda g: PI - g["b"], {0: {"E'"}, 1: {"E"}, 2: {"F'", "M'@b"}})],
        6: [(lambda g: PI + g["d"], {0: {"F'"}, 1: {"E'"}, 2: {"T", "F"}})]}


def mir(nm):
    if nm in ("T", "zero"):
        return nm
    if nm == "Zl":
        return "Zr"
    if nm == "Zr":
        return "Zl"
    if "@" in nm:
        a, th = nm.split("@")
        return (a[:-1] if a.endswith("'") else a + "'") + "@" + th
    return nm[:-1] if nm.endswith("'") else nm + "'"


def geometry(g, m):
    """arb points, arcs and the right-half diagram [(lo name, hi name, element)] from enclosure quantities g."""
    k, c = g["k"], g["c"]
    P, arcs = {}, {}
    if m <= 5:
        P["T"] = (arb(0), g["h"])
    if m <= 4:
        arcs["M"] = ((g["Mx"], g["My"]), arb(1))
        if m <= 2:
            arcs["L"] = ((g["Lx"], g["Ly"]), arb(1))
    elif m == 5:
        arcs["M"] = ((g["Mx"], g["My"]), arb(1))
    if m == 6:
        P["T"] = (arb(0), g["h"])  # z = 0
    if m == 7:
        P["Zr"] = (g["z"], g["h"])
        P["Zl"] = (-g["z"], g["h"])
    if m >= 5:
        arcs["A"] = ((-g["X"] - k * g["H"], g["H"] - k * g["D"]), 1 / c)
    P["E"] = (g["x"], arb(0))
    P["E'"] = (-g["x"], arb(0))
    P["F"] = (g["X"], g["H"])
    P["F'"] = (-g["X"], g["H"])
    for nm, (C, r) in list(arcs.items()):
        arcs[nm + "'"] = ((-C[0], C[1]), r)
    ang = dict(d=g["d"], a=g["a"], b=g["b"], pi=PI, zero=arb(0))
    if m <= 4:
        ang["g"] = g["g"]
    if m == 5:
        ang["j"] = g["j"]
    R = []
    if m <= 2:
        R = [("-d", "d", "T"), ("d", "a", "M"), ("a", "b", "L")] + (
            [("b", "pi", "E")] if m == 0 else [("b", "g", "F"), ("g", "pi", "E")]
        )
    elif m <= 4:
        R = [("-d", "d", "T"), ("d", "b", "M"), ("b", "g", "F"), ("g", "pi", "E")]
    elif m == 5:
        R = [
            ("-d", "d", "T"),
            ("d", "j", "M"),
            ("j", "a", "F"),
            ("a", "b", "A"),
            ("b", "pi", "E"),
        ]
    elif m == 6:
        R = [("-d", "d", "T"), ("d", "a", "F"), ("a", "b", "A"), ("b", "pi", "E")]
    else:
        R = [
            ("-d", "zero", "Zl"),
            ("zero", "d", "Zr"),
            ("d", "a", "F"),
            ("a", "b", "A"),
            ("b", "pi", "E"),
        ]
    neg = lambda nm: (
        nm[1:] if nm.startswith("-") else ("zero" if nm == "zero" else "-" + nm)
    )
    full = list(R)
    for lo, hi, el in R:
        if el in ("T", "Zl", "Zr"):
            continue
        full.append((neg(hi), neg(lo), mir(el)))
    val = lambda nm: -ang[nm[1:]] if nm.startswith("-") else ang[nm]
    return P, arcs, full, val


def all_points(P, arcs, full, val):
    pts = dict(P)
    for lo, hi, el in full:
        if el in arcs:
            C, r = arcs[el]
            for tag, th in (
                (lo.lstrip("-"), val(lo)),
                (hi.lstrip("-"), val(hi)),
                ("m", (val(lo) + val(hi)) / 2),
            ):
                pts[f"{el}@{tag}"] = (C[0] + r * th.sin(), C[1] + r * th.cos())
    return pts


def normals(g):
    s, c, q = g["s"], g["c"], g["q"]
    return [(q, s * s), (-q, c * c), (arb(0), arb(-1))], [PI / 2 - g["t"], -g["t"], PI]


def element_at(full, val, th, exact=None):
    """diagram element containing angle th (reduced to [-pi, pi]); exact = boundary name equal to th exactly."""
    hits = []
    for lo, hi, el in full:
        okl = (exact == lo) or bool(val(lo) <= th)
        okh = (exact == hi) or bool(th <= val(hi))
        if okl and okh:
            hits.append((lo, hi, el))
    return hits


def reduce_pi(x):
    """x - 2 pi n in [-pi, pi], n from the midpoint."""
    import math

    n = math.floor((float(x.mid()) + math.pi) / (2 * math.pi))
    return x - 2 * PI * n, n


def escape(gb, m, gm=None):
    gm = gm or gb
    P, arcs, full, val = geometry(gb, m)
    Pm, arcsm, fullm, valm = geometry(gm, m)
    N3, AL = normals(gb)
    N3m, ALm = normals(gm)
    pts = all_points(P, arcs, full, val)
    # diagram order certified
    for lo, hi, el in full:
        if not (val(hi) - val(lo) > 0):
            if f"span {el.rstrip(chr(39))}" in RELAX:
                continue  # arc span >= 0 by the switch parameter (mid_switch.py), possibly zero
            return f"diagram {el}"
    # breakpoints u = theta - alpha_i (mod 2 pi), with provenance
    bnames = sorted({nm for lo, hi, el in full for nm in (lo, hi)})
    bps = []
    for nm in bnames:
        for i in range(3):
            u, nn = reduce_pi(val(nm) - AL[i] - PI)
            bps.append((u + PI, nm, i))
    bps.sort(key=lambda z: float(z[0].mid()))
    rows = set(SYM.ROWS[m])
    # identity rows: consecutive breakpoints whose signature (at the gm midpoint) is a proved row
    idrows = []
    for (u0, n0, i0), (u1, n1, i1) in zip(bps, bps[1:]):
        if float((u1 - u0).mid()) <= 1e-12:
            continue
        um = (u0 + u1) / 2
        sig = []
        for i in range(3):
            th, _ = reduce_pi(ALm[i] + arb(float(um.mid())))
            h = element_at(fullm, valm, th)
            sig.append(h[0][2] if len(h) == 1 else None)
        if tuple(sig) not in rows:
            continue
        # certify: u1 > u0 and every normal stays inside its element on [u0, u1]
        if not (u1 - u0 > 0) and "row order" not in RELAX:
            return "row order"  # relaxed only where the row's arc span is >= 0 by the switch parameter
        for i in range(3):
            lo, hi, el = next(f for f in full if f[2] == sig[i])
            th0, n_ = reduce_pi(AL[i] + u0)
            th1 = th0 + (u1 - u0)
            ok0 = (n0 == lo and i0 == i) or bool(val(lo) <= th0)
            ok1 = (n1 == hi and i1 == i) or bool(th1 <= val(hi))
            if not (ok0 and ok1):
                return f"row containment {','.join(sig)}"
        idrows.append((u0, n0, i0, u1, n1, i1, tuple(sig)))
    # consistency with the sympy identities: the code's geometry at the midpoint root gives 1 on each row and mark
    def Gval(els, u, Pp, aa, AA, NN):
        tot = arb(-1)
        for i in range(3):
            th = AA[i] + u
            n = (th.sin(), th.cos())
            nx, ny = NN[i]
            w = (nx * nx + ny * ny).sqrt()
            if els[i] in Pp:
                tot += w * (Pp[els[i]][0] * n[0] + Pp[els[i]][1] * n[1])
            else:
                C, r = aa[els[i]]
                tot += w * (C[0] * n[0] + C[1] * n[1] + r)
        return tot
    for (u0, n0, i0, u1, n1, i1, sig) in idrows:
        um = arb(float(((u0 + u1) / 2).mid()))
        if abs(float(Gval(sig, um, Pm, arcsm, ALm, N3m).mid())) > 1e-9: return f'consistency row {",".join(sig)}'
    for which in ((0, 1) if m >= 2 else (0,)):
        u = arb(0) if which == 0 else gm['t'] + PI / 2
        if abs(float(Gval(SYM.mark_elements(m, which), u, Pm, arcsm, ALm, N3m).mid())) > 1e-9: return f'consistency mark {which}'
    if not (TE.THRESH <= 1): return 'rows: exact value 1 below the claimed threshold'
    if len(idrows) != len(rows):
        return f"rows found {len(idrows)} of {len(rows)}"

    def tie_at(u, nm, i_arc, sig):
        """tie sets at a row end u = val(nm) - alpha_{i_arc}: face points for the arc normal, vertices otherwise."""
        nm = "pi" if nm == "-pi" else nm
        tie = {}
        for i in range(3):
            if i == i_arc:
                th = nm
                face = SYM.FACES[m]
                names = set()
                for fnm, e1, e2 in face:
                    for sgn in ("", "-"):
                        bn = sgn + fnm if fnm not in ("zero", "pi") else fnm
                        if bn != th:
                            continue
                        for e in (e1, e2):
                            ee = e if sgn == "" else mir(e)
                            names.add(f"{ee}@{fnm}" if ee in arcs else ee)
                tie[i] = names
            else:
                el = sig[i]
                if el in arcs:
                    return None
                tie[i] = {el}
        return tie

    marks = [(arb(0), SYM.mark_elements(m, 0)), (2 * PI, SYM.mark_elements(m, 0))]
    if m >= 2:
        marks.append((gb["t"] + PI / 2, SYM.mark_elements(m, 1)))

    # N at the bottom (pi or 3 pi/2 + ...): the bottom face E, E' ties
    def mark_tie(els, u):
        tie = {i: {els[i]} for i in range(3)}
        for i in range(3):
            if els[i] in ("E", "E'"):
                th, _ = reduce_pi(AL[i] + u)
                if abs(abs(float(th.mid())) - 3.141592653589793) < 1e-9:
                    tie[i] = {"E", "E'"}
        return tie

    cuts = [(u, mark_tie(els, u), "mark") for u, els in marks]
    for u0, n0, i0, u1, n1, i1, sig in idrows:
        ia = next(i for i in range(3) if sig[i] in arcs)
        t0, t1 = (
            tie_at(u0, n0 if i0 == ia else None, ia, sig),
            tie_at(u1, n1 if i1 == ia else None, ia, sig),
        )
        if t0 is None or t1 is None or not t0[ia] or not t1[ia]:
            return f"row tie {','.join(sig)}"
        cuts.append((u0, t0, "rowstart"))
        cuts.append((u1, t1, "rowend"))
    # near rows: the breakpoint where a degenerate row of the previous mode sits (mode 3: the mode 2 row E', E, L'
    # with L shrunk to the face M'@b-F'; mode 6: the mode 5 row F', E', M with M shrunk to the face T-F). A plain
    # cut (strict value there); only inside the mid_switch window, where eps >= 0 is certified by sign and
    # monotonicity, is it an exact tie ('near' in RELAX)
    for uf, tie in NEAR.get(m, []):
        cuts.append((uf(gb), tie if "near" in RELAX else None, "near"))
    cuts.sort(key=lambda z: float(z[0].mid()))
    # gaps: from each cut to the next, skipping the row interiors
    for (ua, ta, ka), (ub, tb, kb) in zip(cuts, cuts[1:]):
        if ka == "rowstart":
            continue
        if not (ub - ua >= 0):
            return "cut order"
        if not TE.gap_ok(N3, pts, ua, ub, ta, tb):
            return f"gap {float(ua.mid()):.5f}..{float(ub.mid()):.5f}"
    return "ok"


def escape_box(k0, k1, m):
    import mid_kraw as MK

    enc = MK.enclose(k0, k1, m)
    if enc is None:
        return "enclosure"
    return escape(enc[1], m, enc[0])


if __name__ == "__main__":
    from mpmath import mp, mpf

    import mid_cons as MC

    for m in range(8):
        lo, hi = MC.RANGES[m]
        k0 = (mpf(lo) + mpf(hi)) / 2
        print(m, mp.nstr(k0, 8), escape_box(k0, k0 + mpf("0.000005"), m))


def pieces(gb, m, relax=()):
    """every straight piece of the right half has certified positive length: for each face (normal angle th, left
    element, right element), (P2 - P1).e_th > 0 with e_th = (cos th, -sin th); an arc element contributes its point
    C + r n_th. Arc spans are the diagram order checked in escape(). The bottom chord (face pi) is not path."""
    P, arcs, full, val = geometry(gb, m)
    ang = dict(d=gb["d"], a=gb["a"], b=gb["b"], pi=PI, zero=arb(0))
    if m <= 4:
        ang["g"] = gb["g"]
    if m == 5:
        ang["j"] = gb["j"]
    if m == 7:
        ang["d"] = 2 * gb["t"]

    def pt(el, th):
        if el in P:
            return P[el]
        C, r = arcs[el]
        return (C[0] + r * th.sin(), C[1] + r * th.cos())

    half = arb(0)
    for nm, e1, e2 in SYM.FACES[m]:
        if nm == "pi":
            continue
        th = ang[nm]
        P1, P2 = pt(e1, th), pt(e2, th)
        L = (P2[0] - P1[0]) * th.cos() - (P2[1] - P1[1]) * th.sin()
        if not (L > 0) and nm not in relax:
            return f"piece {nm} {e1}-{e2} {L.mid()}"
        half += L / 2 if nm == "zero" else L
    for el, lo, hi in SYM.ARCS_R[m]:
        half += arcs[el][1] * (ang[hi] - ang[lo])
    if not (2 * half).overlaps(gb["Esc"]):
        return "length != Esc"
    return "ok"
