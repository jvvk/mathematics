"""Claude: RT4 insert.md lower bound (both t late), in engine2 (own code, measure from the text).
Masses (scaled; engine units multiply by q): p at 0, j at pi + t, J at pi/2 + t; mu at pi + v: density 1/s on [P, L]
and [R, a0], 1 on [Z1, Z2] (14-17) and [X, C] (12-15); xi on the rotations pi - v of the direct system (left n_v; right c n_{pi-t-v}, s n_{pi+e-v}): density 1 on [r1, r2],
-s on [W - Z2, W - Z1] (14-17). Exact down split Z (left), rest (right). Total mass = q * answer."""

import sys

from flint import arb, ctx
from mpmath import mp, mpf

import engine2 as E

ctx.prec = 160


def measure_box(gm, gb, km):
    P = lambda nm: lambda kk, nm=nm: gm[nm] if kk is km else gb[nm]
    q, t, s = P("q"), P("t"), P("s")
    mode = gb["mode"]
    Wf = lambda kk: E.PI / 2 + t(kk)
    atoms = [
        (lambda kk: arb(0), lambda kk: q(kk) * P("p")(kk), "p0"),
        (lambda kk: E.PI + t(kk), lambda kk: q(kk) * P("j")(kk), "j"),
        (lambda kk: E.PI / 2 + t(kk), lambda kk: q(kk) * P("J")(kk), "J"),
    ]
    qs = lambda kk: q(kk) / s(kk)
    bands = [
        (lambda kk: E.PI + P("P")(kk), lambda kk: E.PI + P("L")(kk), qs, "PL"),
        (lambda kk: E.PI + P("R")(kk), lambda kk: E.PI + P("a0")(kk), qs, "Ra"),
    ]
    if 14 <= mode <= 17:
        bands.append(
            (lambda kk: E.PI + P("Z1")(kk), lambda kk: E.PI + P("Z2")(kk), q, "ZZ")
        )
    if mode <= 15:
        bands.append(
            (lambda kk: E.PI + P("X")(kk), lambda kk: E.PI + P("C")(kk), q, "XC")
        )
    # xi: rotations pi - v of the direct system (left n_v; right c n_{pi-t-v}, s n_{pi+e-v})
    bands.append(
        (lambda kk: E.PI - P("r2")(kk), lambda kk: E.PI - P("r1")(kk), q, "xi1")
    )
    if 14 <= mode <= 17:
        bands.append(
            (
                lambda kk: E.PI - (Wf(kk) - P("Z1")(kk)),
                lambda kk: E.PI - (Wf(kk) - P("Z2")(kk)),
                lambda kk: -s(kk) * q(kk),
                "xis",
            )
        )
    return atoms, bands


def _tag(e):
    return "+".join(sorted(x for x in e.tags if x not in ("LATE", "EARLY")))


def lists_box(mode, gm, gb, order_hint=None):
    km = gm["k"]
    atoms, bands = measure_box(gm, gb, km)
    thr = {"L": [(gm["t"], gb["t"])], "R": [(gm["t"], gb["t"])]}
    L0, R0, W0 = E.build(km, gb["k"], atoms, bands, arb(0), thr, order_hint=order_hint)
    down = -R0[-1].vec[1]
    L, R, W = E.build(km, gb["k"], atoms, bands, gb["Z"], thr, order_hint=order_hint)
    return L, R, W, down


def point(kf, mode):
    import ins_kraw as IK

    kb, kma, K, z0 = IK.krawczyk(mpf(kf), mpf(kf), mode)
    C = IK.compiled(mode)
    g = {nm: IK.A_(f(kma, *K)) for nm, f in C["extra"].items()}
    g["mode"] = mode
    return g


def scan(kf, mode, tol=1e-9):
    g = point(kf, mode)
    L, R, W, down = lists_box(mode, g, g)
    out, worst = [], 0.0
    t = float(g["t"].mid())
    for side, lst in (("L", L), ("R", R)):
        n = len(lst)
        for i in range(n):
            for j in range(i, n):
                has_down = j == n - 1
                if not has_down and any(
                    lst[m].mid_lo <= t + 1e-20 for m in range(i, j + 1)
                ):
                    continue
                Sx = sum((lst[m].vec[0] for m in range(i, j + 1)), arb(0))
                Sy = sum((lst[m].vec[1] for m in range(i, j + 1)), arb(0))
                nr = float((Sx * Sx + Sy * Sy).sqrt().mid())
                worst = max(worst, nr)
                if nr > 1 - tol:
                    out.append(
                        (side, i, j, f"{nr - 1:.2e}", _tag(lst[i]), _tag(lst[j]))
                    )
    Wd = float((W - g["q"] * g["ans"]).mid())
    tags = {sd: [_tag(e) for e in lst] for sd, lst in (("L", L), ("R", R))}
    return worst, Wd, float(down.mid()), float(g["Z"].mid()), out, tags


if __name__ == "__main__":
    import ins_cons as IC

    for md in [int(x) for x in sys.argv[1:]] or range(12, 19):
        lo, hi = map(mpf, IC.RANGES[md])
        km = (lo + hi) / 2
        worst, Wd, down, Z, out, tags = scan(mp.nstr(km, 20), md)
        print(
            f"mode {md} k={mp.nstr(km, 8)} max|S|-1={worst - 1:.3e} W-q*ans={Wd:.1e} down={down:.5f} Z={Z:.5f} "
            f"tight={len(out)}",
            flush=True,
        )
        print("   L", tags["L"])
        print("   R", tags["R"])
        for o in out[:40]:
            print("   ", o)


# ------------------------------------------------------------------ box certificate (both t late)
# Every suffix with down is <= 1 by the argument below (identities in ins_lower_sym, all exact); every interval
# without down (no late element) is tested strictly by engine2. Local angles (outward, from the rotations):
#   left  p0Q t, JN e, XCP [W-C, W-X], RaP [F, r1], xi1N [r1, r2], ZZP = -xisN on [W-Z2, W-Z1], PLP [r2, I], jP pi/2,
#         then Q bands in [pi/2, pi];
#   right jN t, PLN [P, L], ZZN [Z1, Z2], RaN [R, a0], XCN [X, C], p0P e, xi1Q [pi-t-r2, pi-t-r1] (xisQ inside, net
#         density c(1-s)), JQ pi/2, then xi1P (+ xisP inside, net s(1-s)) in [pi/2, pi].
# Left: S(jP) = e_I (defs), so unit density on [F, I] gives S = e_v there; the XC s-band uses the s-band lemma
#   |S|^2 - 1 = 2s[(s - cos g)(1 - cos th) - sin g sin th] <= 0 for 0 <= g, s <= cos g: from its end with the tangent F
#   (g = F - (W - X)) beyond J, and from its start with the tangent A (g = W - C - A, S(W - C) = e_A by (3)) before J;
#   S at the first of JN / XC is e_A, the full sum is top (|top| = 1); after jP every element lies in the closed
#   quadrant [pi/2, pi] (jP horizontal), so later suffixes are bounded by V' = S after jP, |V'| <= 1 tested.
# Right: the full sum mirrors the left one (norm 1); S(xi1Q) = e_G; the xi lemma (density f in [0, 1] from G on,
#   span < pi/2) gives non-increasing norm through the band; after it, the closed quadrant (JQ horizontal).
#   S(p0P) = e_C, unit density on [X, C]; each 1/s band by the half-angle lemma |S|^2 - 1 = (4/s) sin(th/2) f(th),
#   f = sin(th/2)/s - sin(d + th/2) increasing for d >= 0, th + 2d <= 2 pi, th < pi, so <= 0 when the far end has
#   norm <= 1: RaN from its end (S(a0+) = e_X, d = X - a0, far end S(R) = e_{R - 2 atan u} by the chord lemma and
#   relation (1), 13-16; in 12 the gap test), PLN from its end in 13, 14 (S(L+) = e_Z1, d = Z1 - L, S(P) = e_D by the
#   chord lemma) and from its start in 12 (S(P) = e_D by the chord equation, d = P - D, far end the gap test).
LHI = 1  # control: |S| * LHI < 1 on the strictly tested intervals; LHI > 1 must fail somewhere
SIDES = {"L": {"p0Q", "JN", "XCP", "RaP", "xi1N", "ZZP", "xisN", "PLP", "jP", "XCQ", "RaQ", "ZZQ", "PLQ"},
         "R": {"jN", "PLN", "ZZN", "RaN", "XCN", "p0P", "xi1Q", "xisQ", "JQ", "xi1P", "xisP"}}


def _base_tags(lst):
    out = set()
    for el in lst:
        for x in el.tags:
            if x not in ("LATE", "EARLY", "down"):
                out.add(x)
    return out


def lower_box(mode, gm, gb, relax=(), order_hint=None):
    for nm in ("p", "j", "J", "Z"):
        if not (gb[nm] > 0 or (f"mass {nm}" in relax and gb[nm] > -1e-9)):
            return f"mass {nm}"
    try:
        L, R, W, down = lists_box(mode, gm, gb, order_hint)
    except ValueError as ex:
        return f"build {ex}"
    if not (down - gb["Z"] > 0):
        return "down split"
    if not (W - gb["q"] * gb["ans"]).contains(0):
        return "W mismatch"
    g = gb
    s, t, c = g["s"], g["t"], g["c"]
    PI = E.PI
    Wa, e = PI / 2 + t, PI / 2 - t
    # atoms by side and local angle (L: p0 Q at t, J N at e, j P at pi/2; R: j N at t, p0 P at e, J Q at pi/2)
    ATOM = {"L": {"p0": t, "J": e, "j": PI / 2}, "R": {"j": t, "p0": e, "J": PI / 2}}
    for sd, lst in (("L", L), ("R", R)):
        bands = set()
        for el in lst[:-1]:
            for x in el.tags:
                if x in ("LATE", "EARLY"):
                    continue
                if x in ATOM[sd]:
                    if not (el.kind == "atom" or el.kind == "band"):
                        return f"atom {sd} {x}"
                    if el.kind == "atom" and not (el.phi_lo - ATOM[sd][x]).contains(0):
                        return f"atom angle {sd} {x}"
                else:
                    bands.add(x)
        extra = bands - SIDES[sd]
        if extra:
            return f"side {sd} {sorted(extra)}"
    zb, xb = 14 <= mode <= 17, mode <= 15
    nonneg = lambda v, nm: v >= 0 or nm in relax
    # left
    if xb:
        a, b = Wa - g["C"], Wa - g["X"]
        ge = g["F"] - b
        if not (nonneg(ge, "gap XF") and s < ge.cos()):
            return "s-band end"
        # J before the band (a >= e): the end lemma covers it; J inside (a < e): the start lemma on [a, e] as well;
        # undecided: both lemma conditions are required, which covers either order
        if not (a >= e):
            gs = a - g["A"]
            if not (nonneg(gs, "gap AX") and s < gs.cos()):
                return "s-band start"
    else:
        if not (g["F"] - e >= 0):
            return "J after F"
    if zb:
        # 17: W - Z2 - r1 = W - C - F = R - C = 2 atan u (u = Pn17 >= 0 in its window: relax "xi overlap")
        # 15: r2 - (W - Z1) = D - P (r2 = I = W - P, Z1 = D), of the sign of Pn15 (relax "xi overlap 2")
        if not (
            (Wa - g["Z2"] - g["r1"] >= 0 or "xi overlap" in relax)
            and (g["r2"] - (Wa - g["Z1"]) >= 0 or "xi overlap 2" in relax)
        ):
            return "xi overlap"
    if not (g["I"] < PI / 2):
        return "I < pi/2"
    # left after jP: closed quadrant, V' <= 1
    ij = [i for i, el in enumerate(L) if "j" in el.tags]
    if len(ij) != 1 or not (L[ij[0]].tags == {"j"} and L[ij[0]].kind == "atom"):
        return "jP"
    i1 = ij[0]
    for m in range(i1 + 1, len(L) - 1):
        el = L[m]
        if not (el.phi_lo >= PI / 2 and el.phi_hi <= PI):
            return f"down signs L {m}"
    Vx = sum((L[m].vec[0] for m in range(i1 + 1, len(L))), arb(0))
    Vy = sum((L[m].vec[1] for m in range(i1 + 1, len(L))), arb(0))
    if not (Vx * Vx + Vy * Vy <= 1):
        return "Vprime L"
    # right: xi band
    g0, g1 = PI - t - g["r2"], PI - t - g["r1"]
    # 18 near switch 19: g0 - G = pi - t - I - G and Po19 = -sin(t + G + I) = -sin(g0 - G), so g0 - G >= 0 while
    # Po19 <= 0 (relax "xi span G", bridge_switch LREL_O[19])
    if not ((g0 - g["G"] >= 0 or "xi span G" in relax) and g1 - g["G"] < PI / 2 and g1 < PI / 2):
        return "xi band span"
    # 1/s bands
    hl = lambda d, th: d >= 0 and th >= 0 and th < PI and th + 2 * d <= 2 * PI
    # 16 near switch 17: X - a0 = 2 atan u and a0 - R = ap(u) have the sign of u = -Po17, >= 0 for k <= k*
    # (relax "Ra nonneg", ins_switch.LREL_O[17]); the remaining conditions are still tested
    if mode <= 16 and not (
        hl(g["X"] - g["a0"], g["a0"] - g["R"])
        or (
            "Ra nonneg" in relax
            and g["a0"] - g["R"] < PI
            and (g["a0"] - g["R"]) + 2 * (g["X"] - g["a0"]) <= 2 * PI
        )
    ):
        return "1/s band Ra"
    if mode <= 14:
        if mode == 12:
            if not hl(g["P"] - g["D"], g["L"] - g["P"]):
                return "1/s band PL"
        # 14 near switch 15: Z1 - L = 2 atan u0 and L - P = ap(u0) both have the sign of u0 = tan((P - D)/2), >= 0 for
        # k <= k* (relax "PL nonneg", ins_switch.LREL_O[15]); the remaining conditions are still tested
        elif not (
            hl(g["Z1"] - g["L"], g["L"] - g["P"])
            or (
                "PL nonneg" in relax
                and g["L"] - g["P"] < PI
                and (g["L"] - g["P"]) + 2 * (g["Z1"] - g["L"]) <= 2 * PI
            )
        ):
            return "1/s band PL"
    if mode == 12:
        gx = g["X"].cos() + (g["R"].cos() - g["a0"].cos()) / s
        gy = -g["X"].sin() + (-g["R"].sin() + g["a0"].sin()) / s
        if not (gx * gx + gy * gy <= 1 or "crit13" in relax):
            return "gap test 12"
    if mode in (13, 14) and not (g["Z1"] - g["L"] >= 0 or "PL nonneg" in relax):
        return "gap L Z1"
    # 16 near switch 17: R - Z2 = 2 atan u (relax "gap Z2 R")
    if 13 <= mode <= 16 and not ((g["R"] - (g["Z1"] if mode == 13 else g["Z2"])) >= 0 or "gap Z2 R" in relax):
        return "gap Z2 R"
    # right after the xi band: closed quadrant
    ix = [i for i, el in enumerate(R) if "xi1Q" in el.tags]
    if len(ix) != 1:
        return "xi1Q"
    for m in range(ix[0] + 1, len(R) - 1):
        el = R[m]
        if not (el.phi_lo >= PI / 2 and el.phi_hi <= PI):
            # JQ: Q rotated by pi/2 + t is exactly horizontal (direction pi/2)
            if not (el.kind == "atom" and el.tags == {"J"} and el.vec[1].contains(0)):
                return f"down signs R {m}"
    # strict test of every interval without down
    for sd, lst in (("L", L), ("R", R)):
        ok, why, _ = E.check(lst, arb(1), arb(LHI), late_upto=gm["t"], skip_family=False,
                             skip=lambda i, j, l, has_down: has_down)
        if not ok:
            return f"strict {sd} {why}"
    return "ok"


def lower_point(kf, mode, w="1e-9"):
    import ins_kraw as IK

    st, gm, gb = IK.enclose(mpf(kf), mpf(kf) + mpf(w), mode)
    if st != "ok":
        return st
    gm["mode"] = gb["mode"] = mode
    return lower_box(mode, gm, gb)
