"""Claude: rigorous escape (upper bound) of the thin.md paths S, D0, D1 on k-boxes, own code.
G(u) = sum over the scaled normals P, Q, N rotated by u of the path's support >= any triple of path points.
1. Rows (moving point): pi+v (T, O, C_R(v)) and pi-v (O, E, C_L(v)) [S, D]; t+v (E, C_R(v), O), t-v (T, C_L(v), E) [D].
   With the point on the row's own circle the value is exactly 1 (sympy, thin_escape identities below). Otherwise the
   value is 1 + w delta(v), w >= 0, delta the support difference of the actual and own circle at n_v: its sign follows
   from delta/s increasing in v (derivative certified on the whole angle range) and delta = 0 at the switch (exact at
   the root); in D1 the left delta at A is certified > 0.
2. Gaps between rows: fixed triples of path vertices (sinusoids); on an interval shorter than pi, values >= 1 at both
   ends give >= 1 throughout. Ends are strict, or exact: a row end, where the tangent point and T / the endpoint have
   equal projection (tangency), or a mark with an exact identity (u = 0: (E,T,O) = qx + c^2 h = 1; D, u = pi+t: (O,E,T)).
The S path is symmetric in the vertical axis, so the direct system suffices for reflections too."""

from flint import arb, ctx

ctx.prec = 160
PI = arb.pi()


def rot(w, u):
    cu, su = u.cos(), u.sin()
    return (w[0] * cu + w[1] * su, -w[0] * su + w[1] * cu)


def nv(v):
    return (v.sin(), v.cos())


def add(P, r, n):
    return (P[0] + r * n[0], P[1] + r * n[1])


def flip(z):
    return (-z[0], z[1])


def dotp(a, b):
    return a[0] * b[0] + a[1] * b[1]


def path(g, mode):
    k, s, c, q, x = g["k"], g["s"], g["c"], g["q"], g["x"]
    y = x if mode == "S" else x - k / (1 + c)
    h = (1 - q * x) / c**2
    D = c * y + s * h
    M = (-c * D, s * D)
    Np = (-y, -k * (x + y))
    U = (-x - k * h, k * x)
    L = (s * s * y - c * c * x, -q * (x + y))
    one = arb(1)
    d, a, b = g["d"], g["a"], g["b"]
    if mode == "S":
        right = [(M, one, d, a), (L, one, a, b)]
        left = right
        H, A, B = d, a, b
    else:
        H, A, B = g["H"], g["A"], g["B"]
        right = [(M, one, d, a), (Np, 1 / c, a, b)]
        left = [(U, 1 / c, H, A), (L, one, A, B)] if mode == "D0" else [(L, one, A, B)]
    pts = {"T": (arb(0), h), "E": (x, arb(0)), "O": (-y, arb(0))}
    for side, arcs in (("R", right), ("L", left)):
        for i, (C, r, v0, v1) in enumerate(arcs):
            for tag, v in (("0", v0), ("1", v1), ("m", (v0 + v1) / 2)):
                z = add(C, r, nv(v))
                pts[f"{side}{i}{tag}"] = z if side == "R" else flip(z)
    return dict(
        y=y,
        h=h,
        D=D,
        M=M,
        Np=Np,
        U=U,
        L=L,
        right=right,
        left=left,
        pts=pts,
        H=H,
        A=A,
        B=B,
    )


def scaled_normals(g):
    s, c, q = g["s"], g["c"], g["q"]
    return [(q, s * s), (-q, c * c), (arb(0), arb(-1))]


def dominance(g, mode, P):
    """sign certificates for the rows (see 1.). Returns list of failures."""
    s, c, x, k = g["s"], g["c"], g["x"], g["k"]
    y, h = P["y"], P["h"]
    bad = []
    if mode == "S":
        # (L - M)/s = (s x + c h, -(3 c x + s h)), radii equal
        X, Y, cst = s * x + c * h, -(3 * c * x + s * h), arb(0)
        vr = g["d"].union(g["b"])
        if not ((X * vr.cos() - Y * vr.sin()) > 0):
            bad.append("dR increasing")
        # rows t+v (own N') and t-v (own U) in S: the actual envelope point dominates, via
        # (L - N')/s^2 = 2x (1, k), (M - U)/s^2 = (x + k h, h - k x), (1/c - 1)/s^2 = 1/(c(1+c)) (sympy);
        # on [d,a] M >= L and on [a,b] L >= M (envelope), so g_LN > 0 and g_MU > 0 on [d,b] suffice.
        rad = 1 / (c * (1 + c))
        if not (2 * x * (vr.sin() + k * vr.cos()) - rad > 0):
            bad.append("S L dominates Np")
        if not ((x + k * h) * vr.sin() + (h - k * x) * vr.cos() - rad > 0):
            bad.append("S M dominates U")
        return bad
    # right: (N' - M)/s and (1/c - 1)/s = s/(c(1+c))
    X, Y = -s * y + c * h, -((x + y) / c + c * y + s * h)
    vr = g["d"].union(g["b"])
    if not ((X * vr.cos() - Y * vr.sin()) > 0):
        bad.append("dR increasing")
    # left: (L - U)/s and (1 - 1/c)/s = -s/(c(1+c))
    XL, YL = s * (x + y) + h / c, -(c * (x + y) + x / c)
    vl = P["H"].union(P["B"])
    if not ((XL * vl.cos() - YL * vl.sin()) > 0):
        bad.append("dL increasing")
    if mode == "D1" and "D1 delta(A)" not in RELAX:  # relaxed only on the switch window (thin_switch.py 2)
        A = P["A"]
        if not ((XL * A.sin() + YL * A.cos() - s / (c * (1 + c))) > 0):
            bad.append("D1 left delta(A) > 0")
    return bad


def rows(g, mode, P):
    """(u0, u1, tie data at both ends): row u-ranges [lo, hi] with the end ties (normal index -> tied point names)."""
    t = g["t"]
    d, b = g["d"], g["b"]
    H, B = P["H"], P["B"]
    nR = len(P["right"]) - 1
    nL = len(P["left"]) - 1
    R0, R1 = "R00", f"R{nR}1"
    L0, L1 = "L00", f"L{nL}1"  # first and last tangent points
    out = []
    # pi + v, v in [d, b]: (T, O, C_R(v)); ends: C_R(d) ~ T, C_R(b) ~ E (normal N)
    out.append(
        (
            PI + d,
            PI + b,
            {0: {"T"}, 1: {"O"}, 2: {R0, "T"}},
            {0: {"T"}, 1: {"O"}, 2: {R1, "E"}},
        )
    )
    # pi - v, v in [H, B]: (O, E, C_L(v)); u runs pi - B .. pi - H
    out.append(
        (
            PI - B,
            PI - H,
            {0: {"O"}, 1: {"E"}, 2: {L1, "O"}},
            {0: {"O"}, 1: {"E"}, 2: {L0, "T"}},
        )
    )
    if True:  # D: own-circle rows; S: dominance rows (see dominance)
        out.append(
            (
                t + d,
                t + b,
                {0: {"E"}, 1: {R0, "T"}, 2: {"O"}},
                {0: {"E"}, 1: {R1, "E"}, 2: {"O"}},
            )
        )
        out.append(
            (
                2 * PI + t - B,
                2 * PI + t - H,
                {0: {"T"}, 1: {L1, "O"}, 2: {"E"}},
                {0: {"T"}, 1: {L0, "T"}, 2: {"E"}},
            )
        )
    return out


def marks(g, mode):
    t = g["t"]
    m = [
        (arb(0), {0: {"E"}, 1: {"T"}, 2: {"O", "E"}}),
        (2 * PI, {0: {"E"}, 1: {"T"}, 2: {"O", "E"}}),
    ]
    if True:  # (O,E,T) at pi+t: = 1 in D, = 1/c >= 1 in S (sympy), exact lower bound
        m.append((PI + t, {0: {"O"}, 1: {"E", "O"}, 2: {"T"}}))
    return m


def f_val(N3, pts, tri, u):
    return sum((dotp(rot(N3[i], u), pts[tri[i]]) for i in range(3)), arb(0))


def gap_ok(N3, pts, u0, u1, tie0, tie1, depth=0):
    if not ((u1 - u0) < PI):
        return depth < 14 and gap_split(N3, pts, u0, u1, tie0, tie1, depth)
    um = (u0 + u1) / 2
    cands = []
    tri = tuple(
        max(pts, key=lambda nm: float(dotp(rot(N3[i], um), pts[nm]).mid()))
        for i in range(3)
    )
    cands.append(tri)
    for tie in (tie0, tie1):
        if tie is not None:
            for t0 in tie[0]:
                for t1 in tie[1]:
                    for t2 in tie[2]:
                        cands.append((t0, t1, t2))

    def end_ok(tri, u, tie):
        if tie is not None and all(tri[i] in tie[i] for i in range(3)):
            return bool(THRESH <= 1)  # exact value 1 (or 1/c >= 1)
        return bool(f_val(N3, pts, tri, u) - THRESH > 0)

    for tri in cands:
        if end_ok(tri, u0, tie0) and end_ok(tri, u1, tie1):
            return True
    if depth >= 14:
        return False
    return gap_split(N3, pts, u0, u1, tie0, tie1, depth)


def gap_split(N3, pts, u0, u1, tie0, tie1, depth):
    um = (u0 + u1) / 2
    return gap_ok(N3, pts, u0, um, tie0, None, depth + 1) and gap_ok(
        N3, pts, um, u1, None, tie1, depth + 1
    )


def escape(g, mode, gpoint=None):
    P = path(g, mode)
    N3 = scaled_normals(g)
    pts = P["pts"]
    # arc spans nonnegative (positive except the D0 U arc near the switch)
    for side in ("right", "left"):
        for i, (C, r, v0, v1) in enumerate(P[side]):
            if mode == "D0" and side == "left" and i == 0 and "span U" in RELAX:
                continue  # U arc [H, A]: A >= H on the D0 part of the window by thin_switch.py 1
            if not (v1 - v0 >= 0):
                return f"span {side}"
    # consistency of the code's geometry with the sympy identities: own-circle row values, marks and ties
    gp = gpoint if gpoint is not None else g
    bad = consistency(gp, mode, path(gp, mode), scaled_normals(gp))
    if bad: return 'consistency ' + ','.join(bad)
    if not (THRESH <= 1):
        return "rows: exact value 1 below the claimed threshold"
    bad = dominance(g, mode, P)
    if bad:
        return "dominance " + ",".join(bad)
    R = rows(g, mode, P)
    # breakpoints: row ranges (covered), marks (exact), gaps in between
    segs = [(r[0], r[1], "row", r[2], r[3]) for r in R]
    mk = marks(g, mode)
    # order everything on [0, 2pi]
    items = sorted(
        [(float(sg[0].mid()), "rowstart", sg) for sg in segs]
        + [(float(m[0].mid()), "mark", m) for m in mk],
        key=lambda z: z[0],
    )
    # walk from the mark at 0 to the mark at 2 pi: gaps between consecutive covered pieces
    start, end = mk[0], mk[1]
    rest = [z for z in items if not (z[1] == 'mark' and (z[2] is start or z[2] is end))]
    cur_u, cur_tie = start[0], start[1]
    events = []
    for _, kind_, it in rest:
        if kind_ == 'mark':
            events.append(('gap', cur_u, it[0], cur_tie, it[1])); cur_u, cur_tie = it[0], it[1]
        else:
            u0, u1, _, t0, t1 = it
            events.append(('gap', cur_u, u0, cur_tie, t0)); cur_u, cur_tie = u1, t1
    events.append(('gap', cur_u, end[0], cur_tie, end[1]))
    for ev in events:
        _, a0, a1, t0, t1 = ev
        if float((a1 - a0).mid()) <= 0:
            if (a1 - a0).contains(0) or a1 - a0 > 0:
                continue
            return "negative gap"
        if not gap_ok(N3, pts, a0, a1, t0, t1):
            return f"gap {float(a0.mid()):.5f}..{float(a1.mid()):.5f}"
    return "ok"


def escape_box(k0, k1, mode):
    import thin_kraw as TK
    import thin_kraw0 as K0
    from mpmath import mpf

    if mpf(k0) == 0:
        enc = K0.enclose0(mpf(k0), mpf(k1), mode)
    else:
        enc = TK.enclose(mpf(k0), mpf(k1), mode)
    if enc is None:
        return "enclosure"
    return escape(enc[1], mode, gpoint=enc[0])



RELAX: set = set()  # branch conditions settled separately (thin_switch.py), window only
THRESH = 1      # control: a stronger claim (e.g. 1.0001) must fail


def consistency(g, mode, P, N3):
    """each sympy identity, evaluated with the code's own geometry at a sample angle, must enclose its value."""
    bad = []
    t, c = g["t"], g["c"]
    y, h = P["y"], P["h"]
    T, E, O = (arb(0), h), (g["x"], arb(0)), (-y, arb(0))
    vR = (g["d"] + g["b"]) / 2
    vL = (P["H"] + P["B"]) / 2
    own = lambda C, r, v: add(C, r, nv(v))
    checks = {
        "pi+v": (PI + vR, (T, O, own(P["M"], arb(1), vR)), 1),
        "pi-v": (PI - vL, (O, E, flip(own(P["L"], arb(1), vL))), 1),
        "t+v": (t + vR, (E, own(P["Np"], 1 / c, vR), O), 1),
        "t-v": (t - vL, (T, flip(own(P["U"], 1 / c, vL)), E), 1),
        "u=0": (arb(0), (E, T, O), 1),
        "u=pi+t": (PI + t, (O, E, T), 1 if mode != "S" else None),
    }
    for nm, (u, zs, val) in checks.items():
        v = sum((dotp(rot(N3[i], u), zs[i]) for i in range(3)), arb(0))
        target = arb(val) if val is not None else 1 / c
        if not (float(abs((v - target).mid())) + float((v - target).rad()) < 1e-9):
            bad.append(nm)
    # ties: tangent points vs T / endpoints have equal projection onto the row normal at the row ends
    pts = P["pts"]
    nR = len(P["right"]) - 1
    nL = len(P["left"]) - 1
    tie_list = [
        (PI + g["d"], 2, "R00", "T"), (PI + g["b"], 2, f"R{nR}1", "E"),
        (PI - P["H"], 2, "L00", "T"), (PI - P["B"], 2, f"L{nL}1", "O"),
        (t + g["d"], 1, "R00", "T"), (t + g["b"], 1, f"R{nR}1", "E"),
        (t - P["H"], 1, "L00", "T"), (t - P["B"], 1, f"L{nL}1", "O"),
        (arb(0), 2, "O", "E"), (PI + t, 1, "E", "O"),
    ]
    for u, i, p1, p2 in tie_list:
        dv = dotp(rot(N3[i], u), (pts[p1][0] - pts[p2][0], pts[p1][1] - pts[p2][1]))
        if not (float(abs(dv.mid())) + float(dv.rad()) < 1e-9):
            bad.append(f"tie {p1}~{p2}")
    return bad
