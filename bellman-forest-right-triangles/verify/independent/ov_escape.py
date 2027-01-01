"""Claude: RT4 overlap.md escape, own code on direct_escape's interpolation routines (as bridge_escape).
Global scaled coordinates, the symmetric path: right half as built (T on the axis to E = (x, 0)), left half mirrored
(normal angle phi -> -phi, point (x, y) -> (-x, y)), bottom chord E' E. With v = M + sigma u the right half's normal
angles, in traversal order from T:
  sigma = +1: T [-(M-B), M-B] (mode 3: [-(M+C), M+C]), arc U (1/s) [M-B, M-A], (mode 2: arc U2 (1) [M-A, M-i]),
              K [M-A or M-i, M+C], arc V (1) [M+C, M+D] (modes 1, 3), F [M+D, g], E [g, pi];
  sigma = -1: T [-(M-D), M-D], arc V (1) [M-D, M-C] (modes 1, 3), K [M-C, M+A or M+i] (mode 3: F from M-C),
              (mode 2: arc U2 (1) [M+i, M+A]), arc U (1/s) [M+A, M+B], F [M+B, g], E [g, pi].
Rows (value identically 1) and marks are listed in covered(); their identities are proved in ov_escape_sym."""

import inspect

from flint import arb

import direct_escape as DE

PI = DE.PI


def right_faces(g):
    j, sg = g["mode"] % 100, (1 if g["mode"] < 200 else -1)
    M = (PI / 2 + g["t"]) / 2
    A, B, C, D, gg = g["A"], g["B"], g["C"], g["D"], g["g"]
    T, F, E = (arb(0), g["h"]), (g["X"], g["H"]), (g["x"], arb(0))
    K = (g["Kx"], g["Ky"])
    out = []
    if sg == 1:
        if j == 3:
            out.append((M + C, "pt", "T", T))
        else:
            out.append((M - B, "pt", "T", T))
            out.append((M - A, "arc", "U", ((g["Ux"], g["Uy"]), 1 / g["s"])))
            if j == 2:
                out.append((M - g["i"], "arc", "U2", ((g["U2x"], g["U2y"]), arb(1))))
            out.append((M + C, "pt", "K", K))
        if j in (1, 3):
            out.append((M + D, "arc", "V", ((g["Vx"], g["Vy"]), arb(1))))
    else:
        out.append((M - D, "pt", "T", T))
        if j in (1, 3):
            out.append((M - C, "arc", "V", ((g["Vx"], g["Vy"]), arb(1))))
        if j != 3:
            if j == 2:
                out.append((M + g["i"], "pt", "K", K))
                out.append((M + A, "arc", "U2", ((g["U2x"], g["U2y"]), arb(1))))
            else:
                out.append((M + A, "pt", "K", K))
            out.append((M + B, "arc", "U", ((g["Ux"], g["Uy"]), 1 / g["s"])))
    out.append((gg, "pt", "F", F))
    out.append((PI, "pt", "E", E))
    return out  # (upper end of the face's normal range, kind, name, data), from T's upper end


def faces(g, mode=None):
    rf = right_faces(g)
    # right half: T owns [-b0, b0], then consecutive ranges
    right = []
    lo = -rf[0][0]
    for hi, kind, nm, dat in rf:
        right.append((lo if nm != "T" else -hi, hi, nm, kind, dat))
        lo = hi
    left = []
    for lo_, hi_, nm, kind, dat in right:
        if nm == "T":
            continue
        if kind == "pt":
            ld = (-dat[0], dat[1])
        else:
            (cx, cy), r = dat
            ld = ((-cx, cy), r)
        left.append((-hi_, -lo_, nm + "'", kind, ld))
    left.reverse()
    # E' owns [-pi, -g]: the left list starts at -pi
    return left + right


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
# direct_escape.escape requires a face "Y" from direct mode 3 on; the overlap faces have none
exec(inspect.getsource(DE.escape).replace('    if mode >= 3 and "Y" not in pts:\n        return "no Y"\n', ""), globals())
assert '"no Y"' not in inspect.getsource(DE.escape).replace('    if mode >= 3 and "Y" not in pts:\n        return "no Y"\n', "")
normals = DE.normals

def rows_for(mode):
    """(P, Q, N) triples whose value is identically 1 on the arc's u-range, and the arc: G - 1 = (X + s Phi Y + O).n_v
    with N on X and P on the mirror of Y (ov_escape_sym.row_lemma), zero by a centre equation (V in mode 1 by
    ov_escape_sym.v_centre_mode1)."""
    j, sg = mode % 100, (1 if mode < 200 else -1)
    Lp = "T" if sg == 1 else "F'"
    out = []
    if j != 3:
        out.append((("U'", "E'", "K"), "U'"))
    if j in (1, 3):
        out.append(((Lp, "E'", "V"), "V"))
    if j == 2:
        out.append((("K'", "E'", "U2"), "U2"))
    return out


def covered(g, mode):
    """rows over their arc's u-range, with arc points named at the ends, and the marks u = 0 (F, T, bottom:
    qX + s^2 H + c^2 h = 1) and u = pi/2 + t (bottom, E, F': cx + cX + sH = 1)."""
    pts, arcinfo, fs = point_set(g, mode)
    N3 = normals(g)
    rows = []
    for els, Xn in rows_for(mode):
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
                if jj != i and nm in arcinfo:
                    (cx, cy), rr = arcinfo[nm][2], arcinfo[nm][3]
                    ph = N3[jj][0] + uu
                    key = f"{nm}@{Xn}{end}"
                    pts[key] = (cx + rr * ph.sin(), cy + rr * ph.cos())
                    tie[jj] = {key}
            ties.append(tie)
        rows.append((u0, u1, ties[0], ties[1], "row " + ",".join(els)))
    bottom = {"E", "E'"}
    marks = [(arb(0), [{"F"}, {"T"}, bottom], "u=0"), (PI / 2 + g["t"], [bottom, {"E"}, {"F'"}], "u=pi/2+t")]
    j = mode % 100
    sg = 1 if mode < 200 else -1
    M = (PI / 2 + g["t"]) / 2
    rel = g.get("relax", ())
    if j == 0:
        # the two near-tight values of mode 0, as marks whose validity condition is certified on the box (or tied
        # to a switch sign by the relax): (a) N normal at C, P on L', Q on E': value - 1 = sin 2A (s m - tan A)
        # (switch 1 -> 0); (b) N normal at -A, P on K', Q on E': value - 1 = sin 2A (s l - tan A) (switch 0 -> 2)
        # (ov_escape_sym.fixed_mark)
        Lp = "T" if sg == 1 else "F'"
        tanA = g["A"].tan()
        for cond, rl, uu, P_, lab in ((g["s"] * g["m"] - tanA, "smA", g["C"], Lp, "u=C"),
                                      (g["s"] * g["l"] - tanA, "slA", -g["A"], "K'", "u=-A")):
            if not (cond >= 0 or rl in rel):
                continue
            vX = M + sg * uu
            u = red(vX - PI - PI) + PI
            nb = set()
            for f in fs:
                for end, tag in ((f[0], "@0"), (f[1], "@1")):
                    if (end - vX).contains(0) and f[1].mid() > 0:
                        nb.add(f[2] if f[3] == "pt" else f[2] + tag)
            marks.append((u, [{P_}, {"E'"}, nb], lab))
    return rows, marks, pts, N3, fs


def escape_point(kf, mode):
    from mpmath import mpf

    import ov_kraw as OK

    kb, kma, K, z0 = OK.krawczyk(mpf(kf), mpf(kf), mode)
    C = OK.compiled(mode)
    g = {nm: OK.A_(f(kma, *K)) for nm, f in C["extra"].items()}
    g["mode"] = mode
    return g


if __name__ == "__main__":
    import sys

    from mpmath import mp, mpf

    import ov_kraw as OK

    if sys.argv[1:2] == ["map"]:
        mode = int(sys.argv[2])
        lo, hi = map(mpf, OK.RANGES[mode])
        g = escape_point(sys.argv[3] if len(sys.argv) > 3 else (lo + hi) / 2, mode)
        for f in faces(g):
            print(
                f"  face {f[2]:4s} [{float(f[0].mid()):.6f}, {float(f[1].mid()):.6f}] {f[3]}"
            )
        for r in classify(g, mode, 9):
            print(f"{r[0]:.6f} {r[1]:.6f} {r[2]} min {r[3]:.3e} max|.| {r[4]:.3e}")
    else:
        for mode in [int(a) for a in sys.argv[1:]] or OK.MODES:
            lo, hi = map(mpf, OK.RANGES[mode])
            for kf in (lo, (lo + hi) / 2, hi):
                print(mode, mp.nstr(kf, 10), escape(escape_point(kf, mode), mode), flush=True)
