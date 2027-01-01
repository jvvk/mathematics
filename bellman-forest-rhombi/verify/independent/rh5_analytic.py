"""Certified independent recheck (Claude) of the RH5 analytic parts (REPORT s.2, s.4, s.7), 4.823 to 5.9 deg.

Own code from the report text; nothing from route-r5-RH5. Arb at 150 bits.
Per A-cell (.002 deg; one .001 cell at the bottom):
  R  certified unique root r of F_r = 0 over the whole cell (interval Newton), |r/D - r0| < .003, |t/D - t0| < .003;
  S  r > a, t > r + 2a, t + 2a < b, X < J_x < 2X, 0 < J_y < Y, s, k, l > 0, |K| < 1, 2k < 1;
  D  |k''| + |l''| + |f''|/2.26 < .75 along the root (derivatives in a, radians), from exact directional jets;
  L  on the local rectangle |p - r|, |q - t| <= h deg (h by band), split into subboxes: all the s.4 sign, order and
     norm conditions, and the side MASS M = S0 + A_z + A_q + m0 + w2 (sum of the s.4 weights, not the report's
     closed form for G) has a positive definite Hessian in (p, q) on every subbox.
Sanity at each cell midpoint (numerical, 1e-30): M(r, t) = f and grad M(r, t) = 0 (the s.4 stationarity), and the
three vector identities of s.4. With PD Hessian these give M >= f on the rectangle, i.e. (1) with e = 0 locally.
Usage: rh5_analytic.py [run|status]; cells saved in chunks to progress_<stem>.json.
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path

from flint import arb, arb_series, ctx

ctx.prec = 150
PI = arb.pi()
DEG = PI / 180
Q = arb
HERE = Path(__file__).resolve().parent
PROGRESS = HERE / f"progress_{Path(__file__).stem}.json"
H_BAND = [
    ("4.823", "4.84", "0.04"),
    ("4.84", "4.87", "0.06"),
    ("4.87", "4.93", "0.10"),
    ("4.93", "5.05", "0.15"),
    ("5.05", "5.30", "0.20"),
    ("5.30", "5.90", "0.22"),
]
SPLIT = 8  # then adaptive bisection


def tan(x):
    return x.sin() / x.cos()


def geom(a, r):
    b = PI / 2 - a / 2
    cb, sb = b.cos(), b.sin()
    X = 1 / (2 * r.cos())
    c = (X - cb) / sb
    t = b - 2 * c.atan() - a
    z = r + a
    tn = tan((t - z) / 2)
    Jx, Jy = z.cos() - tn * z.sin(), z.sin() + tn * z.cos()
    Tx, Ty = cb + c * sb, sb - c * cb
    d1 = ((Jx - 2 * X) ** 2 + Jy**2).sqrt()
    d2 = ((Tx - Jx) ** 2 + (Ty - Jy) ** 2).sqrt()
    x = (-(Jx - 2 * X) / Jy).atan()
    y = (-(Tx - Jx) / (Ty - Jy)).atan()
    s = ((t - y).cos() - (t - x).cos()) / ((1 + (t - r - a).cos()) * tan(r))
    k = x.sin() - s * r.cos()
    l = x.cos() + s * r.sin()
    return dict(
        F=d1 + d2, b=b, X=X, t=t, J=(Jx, Jy), T=(Tx, Ty), x=x, y=y, s=s, k=k, l=l,
        Delta=s * (2 * (x - r).sin() - s),  # = 1 - |K|^2, identity checked at points
    )


def coef(fun, a, r, u, v, n):
    e_a = arb_series([a, u], prec=n + 1) if u else arb_series([a], prec=n + 1)
    e_r = arb_series([r, v], prec=n + 1) if v else arb_series([r], prec=n + 1)
    val = fun(e_a, e_r)
    return [val[i] for i in range(n + 1)]


def Fr_pair(a, r):
    c = coef(lambda A, R: geom(A, R)["F"], a, r, 0, 1, 2)
    return c[1], 2 * c[2]


def root(aball: arb, amid: arb) -> arb:
    """Unique root of F_r over the whole a-ball, by interval Newton."""
    Adeg = amid / DEG
    r = arb((Q("18.305") + Q("0.205") * (Q("5.9") - Adeg)).mid()) * DEG
    for _ in range(60):
        g, gr = Fr_pair(amid, r)
        r = arb((r - g / gr).mid())
    w = Q("5e-5")
    P = (r - w).union(r + w)
    _, grP = Fr_pair(aball, P)
    # centred form: F_r(a, r) in F_r(amid, r) + F_ar(aball, r) (aball - amid)
    F = lambda A, R: geom(A, R)["F"]
    cA, cR, cP = coef(F, aball, r, 1, 0, 2), coef(F, aball, r, 0, 1, 2), coef(F, aball, r, 1, 1, 2)
    Far = cP[2] - cA[2] - cR[2]
    g0 = Fr_pair(amid, r)[0] + Far * (aball - amid)
    assert grP > 0, "F_rr not positive"
    Nw = r - g0 / grP
    assert Nw.lower() > P.lower() and Nw.upper() < P.upper(), "Newton image not inside"
    return Nw


def mv(key, aball, rball):
    """Centred form of geom(a, r)[key] (or a J/T component) over the balls."""
    amid, rmid = arb(aball.mid()), arb(rball.mid())
    def f(A, R):
        g = geom(A, R)
        if isinstance(key, tuple):
            return g[key[0]][key[1]]
        return g[key]
    c0 = f(amid, rmid)
    ca = coef(f, aball, rball, 1, 0, 1)[1]
    cr = coef(f, aball, rball, 0, 1, 1)[1]
    return c0 + ca * (aball - amid) + cr * (rball - rmid)


def second_derivs(a, r):
    """Enclosures of f'', k'', l'' along r(a) on balls (a, r)."""
    F = lambda A, R: geom(A, R)["F"]
    cA, cR = coef(F, a, r, 1, 0, 3), coef(F, a, r, 0, 1, 3)
    cP, cM = coef(F, a, r, 1, 1, 3), coef(F, a, r, 1, -1, 3)
    Faa, Frr = 2 * cA[2], 2 * cR[2]
    Far = cP[2] - cA[2] - cR[2]
    Faaa, Frrr = 6 * cA[3], 6 * cR[3]
    Farr = (3 * (cP[3] + cM[3]) - Faaa) / 3
    Faar = (3 * (cP[3] - cM[3]) - Frrr) / 3
    r1 = -Far / Frr
    r2 = -(Faar + 2 * Farr * r1 + Frrr * r1 * r1) / Frr
    fpp = Faa - Far * Far / Frr
    out = [fpp]
    for key in ("k", "l"):
        G = lambda A, R, key=key: geom(A, R)[key]
        gA, gR, gP = (
            coef(G, a, r, 1, 0, 2),
            coef(G, a, r, 0, 1, 2),
            coef(G, a, r, 1, 1, 2),
        )
        gaa, grr = 2 * gA[2], 2 * gR[2]
        gar = gP[2] - gA[2] - gR[2]
        out.append(gaa + 2 * gar * r1 + grr * r1 * r1 + gR[1] * r2)
    return out


def local(a, cst, p, q, full: bool):
    """s.4 construction. Returns mass M and (if full) the list of conditions that must be > 0."""
    b = PI / 2 - a / 2
    # cst: k, Delta, x, s, r along the root; d = Kbar . u_p = sin(x - p) - s cos(p - r) (keeps correlation)
    k, Delta = cst["k"], cst["Delta"]
    d = (cst["x"] - p).sin() - cst["s"] * (p - cst["r"]).cos()
    R = (Delta + d * d).sqrt()
    S0 = R - d
    xi = p + R.asin()
    z = p + a
    j = q - z
    tj = tan(j / 2)
    Bx, By = z.cos() - tj * z.sin(), z.sin() + tj * z.cos()
    qa = q + a
    tv = tan((b - qa) / 2)
    Vx, Vy = qa.cos() - tv * qa.sin(), qa.sin() + tv * qa.cos()
    eta = ((Bx - Vx) / (Vy - By)).atan()
    sj = j.sin()
    Az = ((q - eta).cos() - (q - xi).cos()) / sj
    Aq = ((z - xi).cos() - (z - eta).cos()) / sj
    sb = (b - qa).sin()
    m0 = (2 * k * b.sin() - (b - eta).cos()) / sb
    w2 = (qa.cos() * eta.cos() - (2 * k - eta.sin()) * qa.sin()) / sb
    M = S0 + Az + Aq + m0 + w2
    # closed form of the same mass (identity checked by hand from the s.4 dot products, and at points below):
    # G = S0 (1 - cos a + tan(j/2) sin a) - B . Kbar + |V - B| + 2 k V_x, with Kbar = (k, -l)
    G = S0 * (1 - a.cos() + tj * a.sin()) - (k * Bx - cst["l"] * By) + ((Vx - Bx) ** 2 + (Vy - By) ** 2).sqrt() \
        + 2 * k * Vx
    if not full:
        return G, M
    conds = [
        Bx - Vx,
        Vy - By,
        z - xi,
        q - z,
        eta - q,
        qa - eta,
        b - qa,
        eta - xi - 2 * j,
        Az,
        Aq,
        2 * (z - xi).sin() - Az,
        m0,
        2 * (qa - eta).sin() - m0,
        w2,
        1 - 2 * k,
        S0,
    ]
    return M, conds


def hessian_pd(a, cst, P, Qb) -> bool:
    def c2(u, v):
        ep = arb_series([P, u], prec=3) if u else arb_series([P], prec=3)
        eq = arb_series([Qb, v], prec=3) if v else arb_series([Qb], prec=3)
        M, _ = local(a, cst, ep, eq, False)
        return M[2]

    A1, B1 = c2(1, 0), c2(0, 1)
    C1 = c2(1, 1) - A1 - B1
    return bool(A1 > 0 and 4 * A1 * B1 > C1 * C1)


def check_box(a, cst, P, Qb, depth=0) -> int:
    _, conds = local(a, cst, P, Qb, True)
    ok = all(c > 0 for c in conds) and hessian_pd(a, cst, P, Qb)
    if ok:
        return 1
    assert depth < 6, ("local box fails", P, Qb, [float(c.lower()) for c in conds])
    Pm, Qm = arb(P.mid()), arb(Qb.mid())
    n = 0
    for p2 in (P.lower(), P.upper()):
        for q2 in (Qb.lower(), Qb.upper()):
            n += check_box(a, cst, arb(p2).union(Pm), arb(q2).union(Qm), depth + 1)
    return n


def cells() -> list[tuple[str, str, str]]:
    out = [("4.823", "4.824", "0.04")]
    for lo, hi, h in H_BAND:
        x = max(Q(lo), Q("4.824"))
        while x < Q(hi):
            out.append(
                (x.str(6, radius=False), (x + Q("0.002")).str(6, radius=False), h)
            )
            x += Q("0.002")
    return out


def check_cell(lo: str, hi: str, h: str) -> dict:
    Alo, Ahi = Q(lo), Q(hi)
    aball = (Alo * DEG).union(Ahi * DEG)
    amid = arb(aball.mid())
    Aball = Alo.union(Ahi)
    r = root(aball, amid)
    g = {k_: mv(k_, aball, r) for k_ in ("t", "X", "s", "k", "l", "b")}
    t, X = g["t"], g["X"]
    Jx, Jy = mv(("J", 0), aball, r), mv(("J", 1), aball, r)
    Y = mv(("T", 1), aball, r)
    r0 = Q("18.307") + Q("0.205") * (Q("5.9") - Aball)
    t0 = Q("30.258") + Q("0.648") * (Q("5.9") - Aball)
    assert abs(r / DEG - r0) < Q("0.003") and abs(t / DEG - t0) < Q("0.003"), (
        "predictor error"
    )
    b = PI / 2 - aball / 2
    for c in (
        r - aball,
        t - r - 2 * aball,
        b - t - 2 * aball,
        Jx - X,
        2 * X - Jx,
        Jy,
        Y - Jy,
        g["s"],
        g["k"],
        g["l"],
        1 - g["k"] ** 2 - g["l"] ** 2,
        1 - 2 * g["k"],
    ):
        assert c > 0, "s.2/s.7 geometry condition"
    # second-derivative bound and the s.4 local rectangle on subcells of width .0001 deg, each with its own root
    # (ball jets widen fast; the local mass has terms like Delta / R^3 with R small)
    nsub = int(round(float(((Ahi - Alo) / Q("0.0001")).mid())))
    dsum = arb(0)
    hh = Q(h) * DEG
    nbox = 0
    for ii in range(nsub):
        sa = ((Alo + (Ahi - Alo) * ii / nsub) * DEG).union((Alo + (Ahi - Alo) * (ii + 1) / nsub) * DEG)
        sm = arb(sa.mid())
        rs = root(sa, sm)
        fpp, kpp, lpp = second_derivs(sa, rs)
        dsum = dsum.max(abs(kpp) + abs(lpp) + abs(fpp) / Q("2.26"))
        ts = mv("t", sa, rs)
        cst = {key: mv(key, sa, rs) for key in ("k", "l", "Delta", "x", "s")}
        cst["r"] = rs
        for i in range(SPLIT):
            for j in range(SPLIT):
                P = (rs - hh + 2 * hh * i / SPLIT).union(rs - hh + 2 * hh * (i + 1) / SPLIT)
                Qb = (ts - hh + 2 * hh * j / SPLIT).union(ts - hh + 2 * hh * (j + 1) / SPLIT)
                nbox += check_box(sa, cst, P, Qb)
    assert dsum < Q("0.75"), ("second derivative bound", dsum)
    # midpoint sanity: M(r,t) = f, gradient zero, vector identities
    rm = root(amid, amid)
    gm = geom(amid, rm)
    e_p = arb_series([rm, 1], prec=2)
    e_q = arb_series([gm["t"], 1], prec=2)
    assert abs(gm["Delta"] - (1 - gm["k"] ** 2 - gm["l"] ** 2)) < Q("1e-30"), "Delta identity"
    cm = {"k": gm["k"], "l": gm["l"], "Delta": gm["Delta"], "x": gm["x"], "s": gm["s"], "r": rm}
    # G = M identity at sample points of the rectangle
    for fp in ("-1", "0.3", "1"):
        for fq in ("-1", "-0.4", "1"):
            Gv, Mv = local(amid, cm, rm + Q(fp) * Q(h) * DEG, gm["t"] + Q(fq) * Q(h) * DEG, False)
            assert abs(Gv - Mv) < Q("1e-30"), ("G = M identity", float(Gv - Mv))
    Mp, _ = local(amid, cm, e_p, arb_series([gm["t"]], prec=2), False)
    Mq, _ = local(amid, cm, arb_series([rm], prec=2), e_q, False)
    assert (
        abs(Mp[0] - gm["F"]) < Q("1e-30")
        and abs(Mp[1]) < Q("1e-30")
        and abs(Mq[1]) < Q("1e-30")
    ), ("stationarity / value", float(Mp[0] - gm["F"]), float(Mp[1]), float(Mq[1]))
    return {"boxes": nbox, "dsum": float(dsum.upper()), "nsub": nsub}


def main() -> int:
    prog = json.loads(PROGRESS.read_text()) if PROGRESS.exists() else {}
    cs = cells()
    if sys.argv[1:] == ["status"]:
        print(
            f"cells {len(prog)}/{len(cs)}; max dsum {max((v['dsum'] for v in prog.values()), default=0):.4f}"
        )
        return 0
    t0 = time.time()
    for n, (lo, hi, h) in enumerate(cs):
        key = f"{lo}-{hi}"
        if key in prog:
            continue
        prog[key] = check_cell(lo, hi, h)
        if n % 20 == 0 or n == len(cs) - 1:
            PROGRESS.write_text(json.dumps(prog))
            print(
                f"{n + 1}/{len(cs)} {key} {prog[key]} {time.time() - t0:.0f}s",
                flush=True,
            )
    PROGRESS.write_text(json.dumps(prog))
    print(
        f"ALL CERTIFIED: {len(prog)} cells, local boxes {sum(v['boxes'] for v in prog.values())}, "
        f"max |k''|+|l''|+|f''|/2.26 = {max(v['dsum'] for v in prog.values()):.4f} (< .75)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
