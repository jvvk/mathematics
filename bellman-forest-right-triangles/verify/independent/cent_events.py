"""Claude: central.md escape outside the band rotations, own code on direct_escape's interpolation routines.
For k in [.36315, .37151], n in [.149, .246], cos g in [.132, .148] (central.md (6): r = (cos g, sin g), .132 < r_x
< .148, and the n range): x = (1 + n cos(g + t))/(2c), D = (X, H) = (x - n cos g, n sin g), h = (1 - qX - s^2 H)/c^2,
T = (0, h), E = (x, 0), mirrors D', E'. The support of the true minimiser is at least the support of these five points
(they lie on it), so G >= G_TDE. Claim: G_TDE(u) >= 1 for every rotation u outside the band set
U_B = {pi + v: |v - M| <= atan(1/8)} (where (3) on the grid gives >= 1 - 4/m), with equality only at the marks u = 0
((D, T, bottom): qX + s^2 H + c^2 h = 1) and u = pi/2 + t ((bottom, E, D'): cx + cX + sH = 1), both identities by the
definitions (ov_escape_sym.marks). U_B's ends are tested strictly. 3D boxes in (k, n, cos g), bisected on failure."""

import inspect
import json
import sys

from flint import arb, ctx

import direct_escape as DE

ctx.prec = 160
PI = DE.PI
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
):
    exec(inspect.getsource(getattr(DE, _nm)), globals())
Soft = DE.Soft
normals = DE.normals
THRESH = 1


def geom(k, n, cg):
    c = 1 / (1 + k * k).sqrt()
    s = k * c
    q = s * c
    t = k.atan()
    sgv = (1 - cg * cg).sqrt()
    x = (1 + n * (cg * c - sgv * s)) / (2 * c)
    X, H = x - n * cg, n * sgv
    h = (1 - q * X - s * s * H) / (c * c)
    return dict(k=k, n=n, cg=cg, c=c, s=s, q=q, t=t, x=x, X=X, H=H, h=h, g=cg.acos())


def faces(g, mode=None):
    T, Dp, E = (arb(0), g["h"]), (g["X"], g["H"]), (g["x"], arb(0))
    phTD = arb.atan2(
        g["h"] - g["H"], g["X"]
    )  # edge T -> D along e_phi, phi = atan2(h - H, X)
    gg = g["g"]
    return [
        (-PI, -gg, "E'", "pt", (-E[0], E[1])),
        (-gg, -phTD, "D'", "pt", (-Dp[0], Dp[1])),
        (-phTD, phTD, "T", "pt", T),
        (phTD, gg, "D", "pt", Dp),
        (gg, PI, "E", "pt", E),
    ]


def escape_tde(g, maxd=14):
    pts, arcinfo, fs = point_set(g, 0)
    N3 = normals(g)
    M = (PI / 2 + g["t"]) / 2
    w8 = (arb(1) / 8).atan()
    # band set in u: N normal angle pi + u = v (mod 2 pi), v in [M - w8, M + w8]  ->  u in [M - w8 + pi, M + w8 + pi]
    b0, b1 = M - w8 + PI, M + w8 + PI
    bottom = {"E", "E'"}
    items = [
        (arb(0), arb(0), [{"D"}, {"T"}, bottom], [{"D"}, {"T"}, bottom], "u=0"),
        (
            PI / 2 + g["t"],
            PI / 2 + g["t"],
            [bottom, {"E"}, {"D'"}],
            [bottom, {"E"}, {"D'"}],
            "u=pi/2+t",
        ),
        (b0, b1, None, None, "band"),
    ]
    items.sort(key=lambda z: float(z[0].mid()))
    evs = event_ties(g, 0, fs, N3)
    first = [it for it in items if it[4] == "u=0"][0]
    rest = [it for it in items if it is not first]
    cur_u, cur_tie = first[1], first[3]
    for it in rest + [
        (first[0] + 2 * PI, first[1] + 2 * PI, first[2], first[3], "u=2pi")
    ]:
        a0, a1 = cur_u, it[0]
        if (a1 - a0) > 0:
            if not gap_ok(N3, pts, a0, a1, cur_tie, it[2], maxd=maxd):
                cuts = [
                    e
                    for e in evs
                    if float(a0.mid()) + 1e-12
                    < float(e[0].mid())
                    < float(a1.mid()) - 1e-12
                ]
                pts_u = [(a0, cur_tie)] + [(e[0], e[1]) for e in cuts] + [(a1, it[2])]
                for (u0, t0), (u1, t1) in zip(pts_u, pts_u[1:]):
                    if not gap_ok(N3, pts, u0, u1, t0, t1, maxd=maxd):
                        return f"gap {float(u0.mid()):.6f}..{float(u1.mid()):.6f} before {it[4]}"
        cur_u, cur_tie = it[1], it[3]
    return "ok"


def box(k0, k1, n0, n1, c0, c1):
    B = lambda a, b: arb((a + b) / 2, (b - a) / 2 * (1 + 1e-12)) if b > a else arb(a)
    g = geom(B(k0, k1), B(n0, n1), B(c0, c1))
    return escape_tde(g)


def run(maxdepth=14):
    acc, bad = [], []
    stack = [((0.36315, 0.37151), (0.149, 0.246), (0.132, 0.148), 0)]
    while stack:
        (k0, k1), (n0, n1), (c0, c1), dpt = stack.pop()
        r = box(k0, k1, n0, n1, c0, c1)
        if r == "ok":
            acc.append(((k0, k1), (n0, n1), (c0, c1)))
            continue
        if dpt >= maxdepth:
            bad.append(((k0, k1), (n0, n1), (c0, c1), r))
            if len(bad) > 10:
                break
            continue
        # split the widest relative side
        wk, wn, wc = (k1 - k0) / 0.00836, (n1 - n0) / 0.097, (c1 - c0) / 0.016
        if wk >= wn and wk >= wc:
            m = (k0 + k1) / 2
            stack += [
                ((k0, m), (n0, n1), (c0, c1), dpt + 1),
                ((m, k1), (n0, n1), (c0, c1), dpt + 1),
            ]
        elif wn >= wc:
            m = (n0 + n1) / 2
            stack += [
                ((k0, k1), (n0, m), (c0, c1), dpt + 1),
                ((k0, k1), (m, n1), (c0, c1), dpt + 1),
            ]
        else:
            m = (c0 + c1) / 2
            stack += [
                ((k0, k1), (n0, n1), (c0, m), dpt + 1),
                ((k0, k1), (n0, n1), (m, c1), dpt + 1),
            ]
    out = {"accepted": len(acc), "bad": [str(b_) for b_ in bad]}
    json.dump(out, open("cent_events.json", "w"), indent=1)
    print(out)


if __name__ == "__main__":
    if sys.argv[1:2] == ["map"]:
        k, n, cg = (arb(x) for x in sys.argv[2:5])
        g = geom(k, n, cg)
        for r in classify(g, 0, 9):
            print(f"{r[0]:.6f} {r[1]:.6f} {r[2]} min {r[3]:.3e} max|.| {r[4]:.3e}")
        print(escape_tde(g))
    else:
        run()
