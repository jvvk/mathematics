"""Claude: RT4 bridge.md mode 19 escape, own code on direct_escape's interpolation routines (as ins_escape).
Global scaled coordinates; right half as built, left half mirrored (local angle v -> global -v, point (x, y) ->
(-x, y); the left unit arc about Em = (-x, 0) is the arc about E = (x, 0)). Faces over [-pi, pi):
  E' [-pi, -I], K [-I, -B], unit arc about E [-B, -F], V [-F, -A], T [-A, B0], Tr [B0, C], Y [C, G],
  c-arc (centre Yc, radius 1/c) [G, H], E [H, pi].
Rows (value identically 1) and marks are listed in covered(); their identities are proved in bridge_escape_sym."""

import inspect

from flint import arb

import direct_escape as DE

PI = DE.PI


def faces(g, mode=19):
    T = (arb(0), g["h"])
    E = (g["x"], arb(0))
    Ep = (-g["y"], arb(0))
    Y = (g["Yx"], g["Yy"])
    V = (-g["Vx"], g["Vy"])
    K = (-g["Kx"], g["Ky"])
    Tr = (g["Trx"], g["Try"])
    A, F, I, B, C, G, H, B0 = (g[n] for n in ("A", "F", "I", "B", "C", "G", "H", "B0"))
    return [
        (-PI, -I, "E'", "pt", Ep),
        (-I, -B, "K", "pt", K),
        (-B, -F, "unit", "arc", (E, arb(1))),
        (-F, -A, "V", "pt", V),
        (-A, B0, "T", "pt", T),
        (B0, C, "Tr", "pt", Tr),
        (C, G, "Y", "pt", Y),
        (G, H, "carc", "arc", ((g["Ycx"], g["Ycy"]), 1 / g["c"])),
        (H, PI, "E", "pt", E),
    ]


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


ROWS = [(("E", "E", "unit"), "unit"), (("E", "carc", "K"), "carc")]


def covered(g, mode=19):
    """rows (value identically 1, bridge_escape_sym) over their arc's u-range, with arc points named at the ends,
    and the three bottom marks."""
    pts, arcinfo, fs = point_set(g, mode)
    N3 = normals(g)
    rows = []
    for els, Xn in ROWS:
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
    marks = [
        (arb(0), [{"Y"}, {"T"}, bottom], "u=0"),
        (PI + g["t"], [{"E'"}, bottom, {"Tr"}], "u=pi+t"),
        (PI / 2 + g["t"], [bottom, {"E"}, {"V"}], "u=pi/2+t"),
    ]
    return rows, marks, pts, N3, fs


def escape_point(kf, mode=19):
    from mpmath import mpf

    import bridge_kraw as BK

    kb, kma, K, z0 = BK.krawczyk(mpf(kf), mpf(kf), mode)
    C = BK.compiled(mode)
    return {nm: BK.A_(f(kma, *K)) for nm, f in C["extra"].items()}


if __name__ == "__main__":
    import sys

    if sys.argv[1:2] == ["map"]:
        g = escape_point(sys.argv[2] if len(sys.argv) > 2 else "0.5106")
        for r in classify(g, 19, 9):
            print(f"{r[0]:.6f} {r[1]:.6f} {r[2]} min {r[3]:.3e} max|.| {r[4]:.3e}")
    else:
        for kf in sys.argv[1:] or ["0.5100242137", "0.5106", "0.5112915218"]:
            print(kf, escape(escape_point(kf), 19), flush=True)
