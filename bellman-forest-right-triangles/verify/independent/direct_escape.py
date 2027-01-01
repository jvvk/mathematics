"""Claude: direct.md escape (direct motions) from the normal diagram, own code.
Global scaled coordinates, normals n_phi = (sin phi, cos phi); the right half as built, the left half mirrored
(local angle v -> global -v). Faces in increasing phi over [-pi, pi):
  E' [-pi, -F], V [-F, -B] (mode 5: [-F, -A]), L arc [-B, -A], U arc [-A, -H], T [-H, D], K [D, C],
  M arc [C, R] (modes <= 3), Q arc [R, G] (modes <= 0) or Y [R, G] (modes >= 1; modes 4, 5 R = C), E [G, pi].
The path plus the bottom chord is convex (angle orders certified in direct_kraw), so the face owner supports.
The scaled normals P, Q, N have direction angles pi/2 - t, -t, pi and lengths s, c, 1; rotation u adds u.
G(u) = sum |n_i| h(alpha_i + u); on a piece between events each normal keeps its face, so G is exact there."""

from flint import arb, ctx

ctx.prec = 200
PI = arb.pi()


def faces(g, mode):
    """[(phi0, phi1, name, kind, data)], kind 'pt' data (x, y) or 'arc' data ((cx, cy), r); global coordinates."""
    s, c = g["s"], g["c"]
    T = (arb(0), g["h"])
    E = (g["x"], arb(0))
    Ep = (-g["y"], arb(0))
    K = (g["Kx"], g["Ky"])
    Y = (g["Yx"], g["Yy"])
    V = (-g["Vx"], g["Vy"])
    M = ((g["Mx"], g["My"]), arb(1))
    Q = ((g["Qx"], g["Qy"]), 1 / c)
    L = ((-g["Lx"], g["Ly"]), arb(1))
    U = ((-g["Ux"], g["Uy"]), 1 / s)
    F, B, A, H, D, C, R, G = (g[n] for n in ["F", "B", "A", "H", "D", "C", "R", "G"])
    out = [(-PI, -F, "E'", "pt", Ep)]
    if mode == 5:
        out.append((-F, -A, "V", "pt", V))
    else:
        out.append((-F, -B, "V", "pt", V))
        out.append((-B, -A, "L", "arc", L))
    if mode != -1:
        out.append((-A, -H, "U", "arc", U))
    out.append((-H, D, "T", "pt", T))
    out.append((D, C, "K", "pt", K))
    if mode <= 3:
        out.append((C, R, "M", "arc", M))
    if mode <= 0:
        out.append((R, G, "Q", "arc", Q))
    else:
        out.append((C if mode >= 4 else R, G, "Y", "pt", Y))
    out.append((G, PI, "E", "pt", E))
    return out


def normals(g):
    t, s, c = g["t"], g["s"], g["c"]
    return [(PI / 2 - t, s, "P"), (-t, c, "Q"), (PI, arb(1), "N")]


def red(x):
    """reduce an arb angle to [-pi, pi) by its midpoint."""
    import math

    n = math.floor(float(((x + PI) / (2 * PI)).mid()))
    return x - 2 * PI * n


def owner(fs, phi):
    """face index containing phi (midpoint test) ."""
    p = float(red(phi).mid())
    for i, f in enumerate(fs):
        if float(f[0].mid()) <= p <= float(f[1].mid()):
            return i
    return len(fs) - 1


def contrib(face, w, phi):
    kind, dat = face[3], face[4]
    n = (phi.sin(), phi.cos())
    if kind == "pt":
        return w * (dat[0] * n[0] + dat[1] * n[1])
    (cx, cy), r = dat
    return w * (cx * n[0] + cy * n[1] + r)


def G_at(g, mode, u, fs=None):
    fs = fs or faces(g, mode)
    tot = arb(0)
    who = []
    for al, w, nm in normals(g):
        phi = al + u
        i = owner(fs, phi)
        who.append(fs[i][2])
        tot += contrib(fs[i], w, red(phi))
    return tot, tuple(who)


def events(g, mode):
    """sorted event list [(u, normal, boundary name)] in [0, 2 pi)."""
    fs = faces(g, mode)
    ev = []
    for al, w, nm in normals(g):
        for i, f in enumerate(fs):
            b = f[0]
            u = b - al
            u = red(u - PI) + PI  # [0, 2pi)
            ev.append((u, nm, f[2] + "<"))
    ev.sort(key=lambda z: float(z[0].mid()))
    return ev, fs


def classify(g, mode, nsamp=7):
    """numerical map of the pieces at a point g: (u0, u1, owners, min G - 1, max |G - 1|)."""
    ev, fs = events(g, mode)
    us = [e[0] for e in ev] + [ev[0][0] + 2 * PI]
    out = []
    for i in range(len(ev)):
        u0, u1 = us[i], us[i + 1]
        if float((u1 - u0).mid()) < 1e-25:
            continue
        vals, own = [], None
        for jj in range(1, nsamp):
            u = u0 + (u1 - u0) * jj / nsamp
            v, who = G_at(g, mode, u, fs)
            vals.append(float((v - 1).mid()))
            own = who
        out.append(
            (
                float(u0.mid()),
                float(u1.mid()),
                own,
                min(vals),
                max(abs(x) for x in vals),
            )
        )
    return out


def point_g(kf, mode):
    """arb point quantities at kf from the Krawczyk point enclosure."""
    from mpmath import mpf

    import direct_kraw as DK

    kb, kma, K, z0 = DK.krawczyk(mpf(kf), mpf(kf), mode)
    C = DK.compiled(mode)
    return {nm: DK.A_(f(kma, *K)) for nm, f in C["extra"].items()}


if __name__ == "__main__":
    import sys

    from mpmath import mp, mpf

    from direct_cons import RANGES

    for md in [int(x) for x in sys.argv[1:]] or range(-1, 6):
        lo, hi = map(mpf, RANGES[md])
        kf = mp.nstr((lo + hi) / 2, 20)
        g = point_g(kf, md)
        print(f"mode {md} k={kf}")
        for u0, u1, own, mn, mx in classify(g, md):
            tag = "IDENT" if mx < 1e-18 else ("touch" if mn < 1e-12 else "")
            print(f"   [{u0:.6f}, {u1:.6f}] {own} min={mn:.3e} {tag}")


# ---------------------------------------------------------------- box certificate
import json as _json

ROWS = {-1: [("E", "Q", "E'"), ("E'", "E", "L"), ("T", "E'", "M")],
        0: [("E", "Q", "E'"), ("E'", "E", "L"), ("U", "E'", "K"), ("T", "E'", "M")],
        1: [("E'", "E", "L"), ("U", "E'", "K"), ("T", "E'", "M")],
        2: [("E'", "E", "L"), ("U", "E'", "K"), ("T", "E'", "M")],
        3: [("E'", "E", "L"), ("U", "E'", "K"), ("T", "E'", "M")],
        4: [("E'", "E", "L"), ("U", "E'", "K")],
        5: [("U", "E'", "K")]}
THRESH = 1  # control: a stronger claim must fail
DOM = {1: [("M", lambda g: ((g["Qx"], g["Qy"]), 1 / g["c"]), 1, ("E", "M", "E'"))]}


def point_set(g, mode):
    """named fixed points: vertices and arc end/mid points (global)."""
    fs = faces(g, mode)
    pts, arcinfo = {}, {}
    for f in fs:
        if f[3] == "pt":
            pts[f[2]] = f[4]
        else:
            (cx, cy), r = f[4]
            arcinfo[f[2]] = (f[0], f[1], (cx, cy), r)
            for tag, ph in (("0", f[0]), ("1", f[1]), ("m", (f[0] + f[1]) / 2)):
                pts[f[2] + "@" + tag] = (cx + r * ph.sin(), cy + r * ph.cos())
    return pts, arcinfo, fs


def neighbours(fs, name, end):
    """elements across the face boundary at the start ('0') or end ('1') of face `name` (tangent: equal support)."""
    i = [f[2] for f in fs].index(name)
    j = i - 1 if end == "0" else (i + 1) % len(fs)
    f = fs[j]
    other = f[2] if f[3] == "pt" else f[2] + ("@1" if end == "0" else "@0")
    return {name + "@" + end, other}


def f_val(N3, pts, tri, u):
    tot = arb(0)
    for (al, w, _), nm in zip(N3, tri):
        ph = al + u
        P = pts[nm]
        tot += w * (P[0] * ph.sin() + P[1] * ph.cos())
    return tot


class Soft(list):
    """candidate owners at an internal event: used to propose triples, the value is still evaluated strictly."""


def gap_ok(N3, pts, u0, u1, tie0, tie1, depth=0, maxd=16):
    if not ((u1 - u0) < PI):
        return depth < maxd and gap_split(N3, pts, u0, u1, tie0, tie1, depth, maxd)
    um = (u0 + u1) / 2
    names = list(pts)
    best = tuple(max(names, key=lambda nm: float((w * (pts[nm][0] * (al + um).sin() + pts[nm][1] * (al + um).cos())).mid()))
                 for al, w, _ in N3)
    cands = [best]
    for tie in (tie0, tie1):
        if tie is not None:
            import itertools

            cands += list(itertools.product(*tie))

    def end_ok(tri, u, tie):
        if tie is not None and not isinstance(tie, Soft) and all(tri[i] in tie[i] for i in range(3)):
            return THRESH <= 1
        return bool(f_val(N3, pts, tri, u) - THRESH > 0)

    for tri in cands:
        if end_ok(tri, u0, tie0) and end_ok(tri, u1, tie1):
            return True
    if depth >= maxd:
        return False
    return gap_split(N3, pts, u0, u1, tie0, tie1, depth, maxd)


def gap_split(N3, pts, u0, u1, tie0, tie1, depth, maxd):
    um = (u0 + u1) / 2
    return gap_ok(N3, pts, u0, um, tie0, None, depth + 1, maxd) and gap_ok(N3, pts, um, u1, None, tie1, depth + 1, maxd)


def covered(g, mode):
    """rows: (u0, u1, tie0, tie1, label); marks: (u, tie, label)."""
    pts, arcinfo, fs = point_set(g, mode)
    N3 = normals(g)
    nidx = {"P": 0, "Q": 1, "N": 2}
    rows = []
    for els in ROWS[mode]:
        i = [jj for jj, nm in enumerate(els) if nm in arcinfo][0]
        X = els[i]
        p0, p1, _, _ = arcinfo[X]
        al = N3[i][0]
        u0, u1 = p0 - al, p1 - al
        # bring into [0, 2pi)
        sh = red(u0 - PI) + PI - u0
        u0, u1 = u0 + sh, u1 + sh
        ties = []
        for end in ("0", "1"):
            tie = [{nm} for nm in els]
            tie[i] = neighbours(fs, X, end)
            if mode == -1 and X == "M" and end == "0":
                # K's face [D, C] has zero width (u = 0): K = M@0, and T.n_D = K.n_D by the equation (K - T).n_D = 0
                tie[i] = tie[i] | {"T"}
            ties.append(tie)
        rows.append((u0, u1, ties[0], ties[1], "row " + ",".join(els)))
    # dominance rows (direct.md 'Upper bound'): normal i on arc X, compared with the identity row that has circle Y in
    # its place (that row is an identity in the definitions, so it holds for every u): G - 1 >= |n_i| delta(phi),
    # delta = (C_X - C_Y).n_phi + r_X - r_Y. Mode 1: X = M, Y = Q for the Q normal on [C, R] ('the first circle still
    # dominates up to R'): delta' = (C_X - C_Y).e_phi <= 0 on [C, R] and delta(R) = Qdom >= 0 (certified).
    for (Xn, Yc, idx, els) in DOM.get(mode, []):
        p0, p1, CX, rX = arcinfo[Xn]
        CY, rY = Yc(g)
        dX, dY = CX[0] - CY[0], CX[1] - CY[1]
        ph = p0.union(p1)
        dprime = dX * ph.cos() - dY * ph.sin()
        if not (dprime <= 0):
            # subdivide the angle range for the derivative sign
            okd = True
            n_ = 32
            for jj in range(n_):
                a_ = p0 + (p1 - p0) * jj / n_
                b_ = p0 + (p1 - p0) * (jj + 1) / n_
                ph_ = a_.union(b_)
                if not (dX * ph_.cos() - dY * ph_.sin() <= 0):
                    okd = False
                    break
            if not okd:
                rows.append((None, None, None, None, f"dominance derivative {Xn}"))
                continue
        dend = dX * p1.sin() + dY * p1.cos() + rX - rY
        if not (dend >= 0 or g.get("Qdom_ok", False)):
            rows.append((None, None, None, None, f"dominance end {Xn} {dend.str(5)}"))
            continue
        al = N3[idx][0]
        u0, u1 = p0 - al, p1 - al
        sh = red(u0 - PI) + PI - u0
        u0, u1 = u0 + sh, u1 + sh
        tie0 = [{nm} for nm in els]
        tie1 = [{nm} for nm in els]
        tie0[idx] = neighbours(fs, Xn, "0")
        tie1[idx] = neighbours(fs, Xn, "1")
        # ends: value 1 + |n_i| delta >= 1 (delta >= 0 on the whole range): valid interpolation ends
        rows.append((u0, u1, tie0, tie1, "dom " + Xn))
    # corner dominance (modes 4, 5; direct.md: 'the only such angle C uses K, ... since m >= u'): N normal on K over
    # phi in [b, C] with T, E' for P, Q (the M row): G - 1 >= Delta(phi) = (K - M).n_phi - 1 = cos(phi - b) +
    # m sin(phi - b) - 1 (direct_escape_sym.corner_ids): Delta(b) = 0, Delta(C) = sin(delta)(m - u) >= 0, and Delta is
    # concave where (K - M).n_phi > 0, so Delta >= 0 on [b, C].
    if mode in (4, 5):
        b_, C_ = g["b"], g["C"]
        KM = (g["Kx"] - g["Mx"], g["Ky"] - g["My"])
        n_ = 16
        conc = all(bool(KM[0] * ph.sin() + KM[1] * ph.cos() > 0)
                   for ph in ((b_ + (C_ - b_) * jj / n_).union(b_ + (C_ - b_) * (jj + 1) / n_) for jj in range(n_)))
        if not (conc and g["u"] >= 0 and g["mu_ok"]):
            rows.append((None, None, None, None, "corner dominance"))
        else:
            al = N3[2][0]
            u0, u1 = b_ - al, C_ - al
            sh = red(u0 - PI) + PI - u0
            u0, u1 = u0 + sh, u1 + sh
            # at phi = C the N normal is supported by K and Y alike (K's cone ends where Y's begins)
            rows.append((u0, u1, [{"T"}, {"E'"}, {"K"}], [{"T"}, {"E'"}, {"K", "Y"}], "dom K"))
    # at a mark one normal points straight down (angle pi): both bottom endpoints E, E' support it
    marks = [(arb(0), [{"Y" if mode >= 3 else "E"}, {"T"}, {"E", "E'"}], "u=0"),
             (PI + g["t"], [{"E'"}, {"E", "E'"}, {"T"}], "u=pi+t")]
    # u = pi/2 + t: (bottom, E, V) has value c(x + y) + d sin(F - e) = 1 from mode 2 and c(x + y) = 1/w >= 1 before
    # (direct_escape_sym: mark_ge); either way >= 1, a valid interpolation end
    marks.append((PI / 2 + g["t"], [{"E", "E'"}, {"E"}, {"V"} if mode >= 2 else {"V", "E'"}], "u=pi/2+t"))
    # mode 5: N normal at -A (V / U boundary): (E', E, V) has value 1 + z(d w (1 + w) - z)/(1 + w) >= 1
    # (direct_escape_sym.mode5_mark; dw >= 0 certified in direct_kraw, z > 0)
    if mode == 5:
        if not (g["dw_ok"] and g["z"] > 0):
            rows.append((None, None, None, None, "mode 5 mark"))
        marks.append((PI - g["A"], [{"E'"}, {"E"}, {"V", "U@0"}], "u=pi-A"))
        # middle.md 'near the first switch': N at D with K, P and Q both on the left endpoint O = E'. Since the
        # scaled P + Q = -N, the value is (K - O).n_D = 1 - Po6 >= 1 while Po6 = 1 - (K - O).n_D <= 0 (certified on
        # the box, or by the switch-6 sign in its window: relax flag KOnD_ok)
        KOnD = (g["Kx"] + g["y"]) * g["D"].sin() + g["Ky"] * g["D"].cos() - 1
        if KOnD >= 0 or g.get("KOnD_ok", False):
            marks.append((g["D"] + PI, [{"E'"}, {"E'"}, {"T", "K"}], "u=D+pi"))
    return rows, marks, pts, N3, fs


def event_ties(g, mode, fs, N3):
    """every u where one normal crosses a face boundary, with Soft candidate owners (both sides of the boundary)."""
    out = []
    names = [f[2] for f in fs]
    for i, (al, w, nm) in enumerate(N3):
        for jf, f in enumerate(fs):
            u = f[0] - al
            u = red(u - PI) + PI
            prev = fs[jf - 1]
            left = prev[2] if prev[3] == "pt" else prev[2] + "@1"
            right = f[2] if f[3] == "pt" else f[2] + "@0"
            cand = []
            for ii in range(3):
                if ii == i:
                    cand.append({left, right})
                else:
                    ph = red(N3[ii][0] + u)
                    o = fs[owner(fs, ph)]
                    if o[3] == "pt":
                        cand.append({o[2]})
                    else:
                        cand.append({o[2] + "@0", o[2] + "@1", o[2] + "@m"})
            out.append((u, Soft(cand)))
    return out


def escape(g, mode, maxd=16):
    rows, marks, pts, N3, fs = covered(g, mode)
    for r in rows:
        if r[0] is None:
            return r[4]
    evs = event_ties(g, mode, fs, N3)
    if mode >= 3 and "Y" not in pts:
        return "no Y"
    items = [(r[0], r[1], r[2], r[3], r[4]) for r in rows] + [(m[0], m[0], m[1], m[1], m[2]) for m in marks]
    items.sort(key=lambda z: float(z[0].mid()))
    # the cyclic walk starts at the mark u = 0 (first item) and returns to 2 pi
    first = [it for it in items if it[4] == "u=0"][0]
    rest = [it for it in items if it is not first]
    cur_u, cur_tie = first[1], first[3]
    for it in rest + [(first[0] + 2 * PI, first[1] + 2 * PI, first[2], first[3], "u=2pi")]:
        a0, a1 = cur_u, it[0]
        w = a1 - a0
        if not (w > 0):
            if not (w < 0):  # overlapping / touching cover: nothing to check
                pass
            # overlapping cover (row ranges overlap) is fine
        else:
            # split at the internal events (a normal crossing a face boundary: G has a kink there)
            if not gap_ok(N3, pts, a0, a1, cur_tie, it[2], maxd=maxd):
                cuts = [e for e in evs if float(a0.mid()) + 1e-12 < float(e[0].mid()) < float(a1.mid()) - 1e-12]
                pts_u = [(a0, cur_tie)] + [(e[0], e[1]) for e in cuts] + [(a1, it[2])]
                for (b0, t0), (b1, t1) in zip(pts_u, pts_u[1:]):
                    if not gap_ok(N3, pts, b0, b1, t0, t1, maxd=maxd):
                        return f"gap {float(b0.mid()):.6f}..{float(b1.mid()):.6f} before {it[4]}"
        if float(it[1].mid()) > float(cur_u.mid()):
            cur_u, cur_tie = it[1], it[3]
    return "ok"


def escape_box(k0, k1, mode, relax=(), maxd=16):
    import direct_kraw as DK

    st, gm, gb = DK.enclose(k0, k1, mode, relax)
    if st != "ok":
        return "enclosure " + st
    return escape(gb, mode, maxd)
