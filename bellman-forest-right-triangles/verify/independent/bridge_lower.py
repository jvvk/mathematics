"""Claude: RT4 bridge.md mode 19 lower bound (both t late), in engine2 (own code, measure from the text).
Masses (scaled; engine units multiply by q): p at 0, j at pi + t, J at pi/2 + t; xi on the rotations pi - v of the
direct system: density 1 on [F, B] and 1/c on [b, d]. No mu. Exact down split Z = sin I (left), rest (right).
Total mass = q * answer."""

import sys

from flint import arb, ctx
from mpmath import mp, mpf

import engine2 as E
import ins_lower as IL

ctx.prec = 160


def measure_box(gm, gb, km):
    P = lambda nm: lambda kk, nm=nm: gm[nm] if kk is km else gb[nm]
    q, t, c = P("q"), P("t"), P("c")
    atoms = [
        (lambda kk: arb(0), lambda kk: q(kk) * P("p")(kk), "p0"),
        (lambda kk: E.PI + t(kk), lambda kk: q(kk) * P("j")(kk), "j"),
        (lambda kk: E.PI / 2 + t(kk), lambda kk: q(kk) * P("J")(kk), "J"),
    ]
    bands = [
        (lambda kk: E.PI - P("B")(kk), lambda kk: E.PI - P("F")(kk), q, "xi1"),
        (lambda kk: E.PI - P("d")(kk), lambda kk: E.PI - P("b")(kk), lambda kk: q(kk) / c(kk), "xic"),
    ]
    return atoms, bands


def lists_box(gm, gb, order_hint=None):
    km = gm["k"]
    atoms, bands = measure_box(gm, gb, km)
    thr = {"L": [(gm["t"], gb["t"])], "R": [(gm["t"], gb["t"])]}
    L0, R0, W0 = E.build(km, gb["k"], atoms, bands, arb(0), thr, order_hint=order_hint)
    down = -R0[-1].vec[1]
    L, R, W = E.build(km, gb["k"], atoms, bands, gb["Z"], thr, order_hint=order_hint)
    return L, R, W, down


LHI = 1  # control: |S| * LHI < 1 on the strictly tested intervals; LHI > 1 must fail somewhere
ORDER = {"L": ["p0", "J", "xi1N", "xicN", "j", "down"], "R": ["j", "p0", "xicQ", "xi1Q", "J", "xicP", "xi1P", "down"]}


def lower_box(gm, gb, relax=(), order_hint=None):
    """both t late. Suffixes with down: the identities of bridge_lower_sym (L1-L5, R0-R4, all exact) and the
    conditions tested here; intervals without down: strict engine2 test."""
    g = gb
    for nm in ("p", "j", "J", "Z"):
        if not (g[nm] > 0 or (f"mass {nm}" in relax and g[nm] > -1e-9)):
            return f"mass {nm}"
    if order_hint is None and (g["dl"] >= 0 or "gap Bb" in relax):
        # b - B = dl >= 0 certified on the box: the unit band [F, B] precedes the 1/c band [b, d] on the left, and
        # on the right the c-arc band [G, H] (H = pi - t - b) precedes [pi - t - B, pi - t - F]
        pairs = {("L", "xi1N", "xicN"), ("R", "xicQ", "xi1Q"), ("R", "xicP", "xi1P")}
        order_hint = lambda sd, pr, el: (sd, IL._tag(pr), IL._tag(el)) in pairs
    try:
        L, R, W, down = lists_box(gm, gb, order_hint)
    except ValueError as ex:
        return f"build {ex}"
    if not (down - g["Z"] > 0):
        return "down split"
    if not (W - g["q"] * g["ans"]).contains(0):
        return "W mismatch"
    PI = E.PI
    s, t, c = g["s"], g["t"], g["c"]
    e = PI / 2 - t
    for sd, lst in (("L", L), ("R", R)):
        tags = [IL._tag(el) for el in lst]
        if tags != ORDER[sd]:
            return f"order {sd} {tags}"
    at = lambda el, ang: el.kind == "atom" and (el.phi_lo - ang).contains(0)
    if not (at(L[0], t) and at(L[1], e) and at(L[4], PI / 2) and at(R[0], t) and at(R[1], e) and at(R[4], PI / 2)):
        return "atom angles"
    if not (R[4].vec[1].contains(0)):
        return "JQ horizontal"
    # left: J (at e) before the unit band [F, B] (F - e = asin z > 0), B <= b (b - B = dl >= 0), lemma C on [b, d]
    if not (g["F"] - e >= 0 and (g["dl"] >= 0 or "gap Bb" in relax)):
        return "left gaps"
    if not (c + (2 * g["ph"]) ** 2 / 2 <= 1):  # d - b = 2 ph
        return "lemma C"
    # right: xi lemma from G (densities 1 on [G, H], c on [pi - t - B, pi - t - F], 0 between), span < pi/2
    top = PI - t - g["F"]
    if not (top - g["G"] < PI / 2 and top < PI / 2 and (g["dl"] >= 0 or "gap Bb" in relax)):  # (pi - t - B) - H = b - B
        return "xi band span"
    for m in range(5, len(R) - 1):
        if not (R[m].phi_lo >= PI / 2 and R[m].phi_hi <= PI):
            return f"down signs R {m}"
    for sd, lst in (("L", L), ("R", R)):
        ok, why, _ = E.check(lst, arb(1), arb(LHI), late_upto=gm["t"], skip_family=False,
                             skip=lambda i, j, l, has_down: has_down)
        if not ok:
            return f"strict {sd} {why}"
    return "ok"


def lower_point(kf, w="1e-9"):
    import bridge_kraw as BK

    st, gm, gb = BK.enclose(mpf(kf), mpf(kf) + mpf(w), 19)
    if st != "ok":
        return st
    gm["mode"] = gb["mode"] = 19
    return lower_box(gm, gb)


def point(kf):
    import bridge_kraw as BK

    kb, kma, K, z0 = BK.krawczyk(mpf(kf), mpf(kf), 19)
    C = BK.compiled(19)
    g = {nm: BK.A_(f(kma, *K)) for nm, f in C["extra"].items()}
    g["mode"] = 19
    return g


def scan(kf, tol=1e-9):
    g = point(kf)
    L, R, W, down = lists_box(g, g)
    out, worst = [], 0.0
    t = float(g["t"].mid())
    for side, lst in (("L", L), ("R", R)):
        n = len(lst)
        for i in range(n):
            for j in range(i, n):
                has_down = j == n - 1
                if not has_down and any(lst[m].mid_lo <= t + 1e-20 for m in range(i, j + 1)):
                    continue
                Sx = sum((lst[m].vec[0] for m in range(i, j + 1)), arb(0))
                Sy = sum((lst[m].vec[1] for m in range(i, j + 1)), arb(0))
                nr = float((Sx * Sx + Sy * Sy).sqrt().mid())
                worst = max(worst, nr)
                if nr > 1 - tol:
                    out.append((side, i, j, f"{nr - 1:.2e}", IL._tag(lst[i]), IL._tag(lst[j])))
    Wd = float((W - g["q"] * g["ans"]).mid())
    tags = {sd: [(IL._tag(e), e.kind, round(float(e.phi_lo.mid()), 4), round(float(e.phi_hi.mid()), 4)) for e in lst]
            for sd, lst in (("L", L), ("R", R))}
    return worst, Wd, float(down.mid()), float(g["Z"].mid()), out, tags, g


if __name__ == "__main__" and sys.argv[1:2] == ["box"]:
    for kf in sys.argv[2:] or ["0.5100242137", "0.5106", "0.5112915200"]:
        print(kf, lower_point(kf), flush=True)
    sys.exit()

if __name__ == "__main__":
    for kf in sys.argv[1:] or ["0.5100242137", "0.5106", "0.5112915218"]:
        worst, Wd, down, Z, out, tags, g = scan(kf)
        print(f"k={kf} max|S|-1={worst - 1:.3e} W-q*ans={Wd:.1e} down={down:.5f} Z={Z:.5f} tight={len(out)}", flush=True)
        print("   L", tags["L"])
        print("   R", tags["R"])
        print("   angles", {n: round(float(g[n].mid()), 4) for n in ("t", "A", "F", "B", "b", "d", "I", "G", "H", "C")})
        for o in out[:40]:
            print("   ", o)
