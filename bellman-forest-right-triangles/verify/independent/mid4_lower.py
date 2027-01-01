"""Claude: RT4 middle.md lower bound (both t late), point scan in engine2 (own code, measure from the text).
Masses (scaled; engine units multiply by q): p at 0, j at pi + t, J at pi/2 + t; mu at pi + v with density 1 on
[S, D] and [X, X1], 1/s on [P, a0] and [a, b] (no P band in mode 6). Exact down split Z (left), rest (right).
Checks: total mass = q * answer; every permitted interval (late both) has |S| <= 1 (tight ones listed)."""

import os
import sys

from flint import arb, ctx
from mpmath import mp

import engine2 as E
from mid4_cons import mode_of, solve

ctx.prec = 160
A_ = lambda v: arb(mp.nstr(v, 45))
SPLIT = int(os.environ.get("SPLIT", "1"))
NAMES = [
    "q",
    "t",
    "s",
    "c",
    "p",
    "j",
    "J",
    "a",
    "b",
    "S",
    "D",
    "X",
    "X1",
    "C",
    "G",
    "A",
    "H",
    "F",
    "I",
    "Z",
    "ans",
    "x",
    "y",
]


def measure(g):
    q, t, s = g["q"], g["t"], g["s"]
    C = lambda v: lambda kk, v=v: v
    atoms = [
        (C(arb(0)), C(q * g["p"]), "p0"),
        (C(E.PI + t), C(q * g["j"]), "j"),
        (C(E.PI / 2 + t), C(q * g["J"]), "J"),
    ]
    bands = []
    if g["mode"] <= 10:
        bands.append((C(E.PI + g["S"]), C(E.PI + g["D"]), C(q), "SD"))
    if g["mode"] >= 8:
        bands.append((C(E.PI + g["X"]), C(E.PI + g["X1"]), C(q), "XX"))
    if g["mode"] >= 7:
        bands.append((C(E.PI + g["P"]), C(E.PI + g["a0"]), C(q / s), "Pa"))
    if g["mode"] <= 8:
        bands.append((C(E.PI + g["a"]), C(E.PI + g["b"]), C(q / s), "Mab"))
    if SPLIT > 1:
        nb = []
        for x0, x1, rho, tag in bands:
            a0, a1 = x0(None), x1(None)
            for i in range(SPLIT):
                nb.append(
                    (
                        C(a0 + (a1 - a0) * i / SPLIT),
                        C(a0 + (a1 - a0) * (i + 1) / SPLIT),
                        rho,
                        f"{tag}{i}",
                    )
                )
        bands = nb
    return atoms, bands


def quantities(kk):
    md = mode_of(kk)
    S, _ = solve(kk, md)
    g = {nm: A_(S[nm]) for nm in NAMES}
    if md >= 7:
        g["P"], g["a0"] = A_(S["P"]), A_(S["a0"])
    g["mode"] = md
    return g


def lists(g):
    atoms, bands = measure(g)
    thr = {"L": [(g["t"], g["t"])], "R": [(g["t"], g["t"])]}
    kk = g["s"] / g["c"]
    L0, R0, W = E.build(kk, kk, atoms, bands, arb(0), thr)
    down = -R0[-1].vec[1]
    L, R, W = E.build(kk, kk, atoms, bands, g["Z"], thr)
    return L, R, W, down


def scan(kk, tol=1e-9):
    g = quantities(kk)
    L, R, W, down = lists(g)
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
                        (
                            side,
                            i,
                            j,
                            round(nr - 1, 12),
                            sorted(lst[i].tags),
                            sorted(lst[j].tags),
                        )
                    )
    Wd = float((W - g["q"] * g["ans"]).mid())
    tags = {sd: [sorted(e.tags) for e in lst] for sd, lst in (("L", L), ("R", R))}
    return g["mode"], worst, Wd, float(down.mid()), float(g["Z"].mid()), out, tags


if __name__ == "__main__":
    for kk in sys.argv[1:] or [
        ".347",
        ".355",
        ".36",
        ".365",
        ".38",
        ".41",
        ".422",
        ".43",
        ".44",
        ".45",
        ".456",
    ]:
        md, worst, Wd, down, Z, out, tags = scan(kk)
        print(
            f"k={kk} mode={md} max|S|-1={worst - 1:.3e} W-q*ans={Wd:.1e} down={down:.5f} Z={Z:.5f} tight={len(out)}",
            flush=True,
        )
        print("   L", tags["L"])
        print("   R", tags["R"])
        for o in out[:10]:
            print("   ", o)


# ------------------------------------------------------------------ box certificate (both t late)
# Tight region per side: from START to END (tags as engine2 names them; the J atom and the XX band on the left may
# come in either order or merged). Inside it every suffix with down is <= 1: at element starts it is the unit tangent
# (mid4_lower_sym, exact); inside unit bands it is e_v; inside 1/s bands by the half-angle lemma (|S|^2 - 1 =
# 2 sin(th/2)[alpha sin(th/2) - gamma cos(th/2)], zero at both ends by relation (1)); inside the left s bands by
# |S|^2 - 1 = 2s[(s - cos phi)(1 - cos th) - sin phi sin th] <= 0 when s <= cos phi (phi the gap to the unit
# tangent next to the band). After END: every element but down in the closed quadrant phi in [pi/2, pi] (j exactly
# horizontal), so later suffixes shrink in both coordinates from V' = suffix after END, |V'| <= 1.
START = {"L": {6: "MabP", 7: "MabP", 8: "MabP", 9: None, 10: "p0", 11: "p0"},
         "R": {6: "SDN", 7: "SDN", 8: "SDN", 9: "SDN", 10: "j", 11: "j"}}
END = {"L": {6: "SDP", 7: "SDP", 8: "SDP", 9: "SDP", 10: "SDP", 11: "j"}, "R": {m: "J" for m in range(6, 12)}}
REGION = {
    ("L", 6): ["MabP", "J", "SDP"], ("L", 7): ["MabP", "J", "PaP", "SDP"], ("L", 8): ["MabP", "JX", "PaP", "SDP"],
    ("L", 9): ["JX", "PaP", "SDP"], ("L", 10): ["p0", "JX", "PaP", "SDP"], ("L", 11): ["p0", "JX", "PaP", "j"],
    ("R", 6): ["SDN", "MabN", "p0", "J"], ("R", 7): ["SDN", "PaN", "MabN", "p0", "J"],
    ("R", 8): ["SDN", "PaN", "XXN", "MabN", "p0", "J"], ("R", 9): ["SDN", "PaN", "XXN", "p0", "J"],
    ("R", 10): ["j", "SDN", "PaN", "XXN", "p0", "J"], ("R", 11): ["j", "PaN", "XXN", "p0", "J"]}
LHI = 1  # control: |S| * LHI < 1 on the strictly tested intervals; LHI > 1 must fail somewhere


def _tag(e):
    return "+".join(sorted(x for x in e.tags if x not in ("LATE", "EARLY")))


def _collapse(tags):
    """repeat-free tag sequence, with the J atom and the XXP band (either order, or merged) as one slot 'JX'."""
    out = []
    for tg in tags:
        tg = "JX" if tg in ("J+XXP", "XXP") or (tg == "J" and "XXP" in tags) or tg == "J+XXP" else tg
        if not out or out[-1] != tg:
            out.append(tg)
    return out


def measure_box(gm, gb, km):
    P = lambda nm: (lambda kk, nm=nm: gm[nm] if kk is km else gb[nm])
    q, t, s = P("q"), P("t"), P("s")
    mode = gb["mode"]
    atoms = [(lambda kk: arb(0), lambda kk: q(kk) * P("p")(kk), "p0"),
             (lambda kk: E.PI + t(kk), lambda kk: q(kk) * P("j")(kk), "j"),
             (lambda kk: E.PI / 2 + t(kk), lambda kk: q(kk) * P("J")(kk), "J")]
    bands = []
    if mode <= 10:
        bands.append((lambda kk: E.PI + P("S")(kk), lambda kk: E.PI + P("D")(kk), q, "SD"))
    if mode >= 8:
        bands.append((lambda kk: E.PI + P("X")(kk), lambda kk: E.PI + P("X1")(kk), q, "XX"))
    if mode >= 7:
        bands.append((lambda kk: E.PI + P("P")(kk), lambda kk: E.PI + P("a0")(kk), lambda kk: q(kk) / s(kk), "Pa"))
    if mode <= 8:
        bands.append((lambda kk: E.PI + P("a")(kk), lambda kk: E.PI + P("b")(kk), lambda kk: q(kk) / s(kk), "Mab"))
    return atoms, bands


def lower_box(mode, gm, gb, relax=(), order_hint=None):
    km = gm["k"]
    for nm in ("p", "j", "J", "Z"):
        if not (gb[nm] > 0 or (f"mass {nm}" in relax and gb[nm] > -1e-9)):
            return f"mass {nm}"
    atoms, bands = measure_box(gm, gb, km)
    thr = {"L": [(gm["t"], gb["t"])], "R": [(gm["t"], gb["t"])]}
    try:
        L0, R0, W0 = E.build(km, gb["k"], atoms, bands, arb(0), thr, order_hint=order_hint)
        down = -R0[-1].vec[1]
        if not (down - gb["Z"] > 0):
            return "down split"
        L, R, W = E.build(km, gb["k"], atoms, bands, gb["Z"], thr, order_hint=order_hint)
    except ValueError as ex:
        return f"build {ex}"
    if not (W - gb["q"] * gb["ans"]).contains(0):
        return "W mismatch"
    s, Wa = gb["s"], E.PI / 2 + gb["t"]
    # s-band lemma conditions (left): XX band [W - X1, W - X] inside [A, F]; SD band beyond I
    if mode >= 8:
        for nm, phi in (("XX after J", gb["F"] - (Wa - gb["X"])), ("XX before J", (Wa - gb["X1"]) - gb["A"])):
            if not ((phi >= 0 or f"phi {nm}" in relax) and s < phi.cos()):
                return f"s-band {nm}"
    if mode <= 10:
        phi = (Wa - gb["D"]) - gb["I"]
        if not ((phi >= 0 or "phi SD" in relax) and s < phi.cos()):
            return "s-band SD"
    for side, lst in (("L", L), ("R", R)):
        tags = [_tag(e) for e in lst]
        st_tag = START[side][mode]
        if st_tag is None:  # mode 9 left: the first of J / XXP / J+XXP
            i0 = min(i for i, tg in enumerate(tags) if tg in ("J", "XXP", "J+XXP"))
        else:
            if st_tag not in tags:
                return f"no start {side} {tags}"
            i0 = tags.index(st_tag)
        ends = [i for i, tg in enumerate(tags) if tg == END[side][mode]]
        if not ends:
            return f"no end {side} {tags}"
        i1 = ends[-1]
        reg = _collapse(tags[i0:i1 + 1])
        if reg != REGION[(side, mode)]:
            return f"region {side} {reg} vs {REGION[(side, mode)]}"
        # after the region: closed quadrant, j exactly horizontal; V' bound
        for m in range(i1 + 1, len(lst) - 1):
            el = lst[m]
            if not (el.phi_lo >= E.PI / 2 and el.phi_hi <= E.PI):
                if not (_tag(el) == "j" and el.kind == "atom" and el.vec[1].contains(0)):
                    near = el.phi_lo > E.PI / 2 - 1e-6 and el.phi_hi < E.PI + 1e-6
                    if not (f"down {side} {_tag(el)}" in relax and near):
                        return f"down signs {side} {m} {_tag(el)}"
        Vx = sum((lst[m].vec[0] for m in range(i1 + 1, len(lst))), arb(0))
        Vy = sum((lst[m].vec[1] for m in range(i1 + 1, len(lst))), arb(0))
        # END a band (left SD): |V'| <= 1 is the s-band lemma at full width (condition checked above)
        if lst[i1].kind == "atom" and not (Vx * Vx + Vy * Vy <= 1 or f"Vprime {side}" in relax):
            return f"Vprime {side} {(Vx * Vx + Vy * Vy - 1).str(5)}"
        # "late L full" (switch 10 window, mode 9): the whole left sum (p0 .. down) is top = (cos H + q p, c^2 p - sin H)
        # on the root (mid4_lower_sym.top9_identity), so |S|^2 - 1 = Po10 <= 0 on the outgoing side
        full = f"late {side} full" in relax
        skip = lambda i, j, l, has_down, i0=i0, full=full: has_down and (i >= i0 or (full and i == 0))
        ok, why, _ = E.check(lst, arb(1), arb(LHI), late_upto=gm["t"], skip_family=False, skip=skip)
        if not ok:
            return f"late {side} {why}"
    return "ok"


def lower_point(kk, w="1e-9"):
    from mpmath import mpf

    import mid4_kraw as MK

    md = mode_of(kk)
    st, gm, gb = MK.enclose(mpf(kk), mpf(kk) + mpf(w), md)
    return lower_box(md, gm, gb) if st == "ok" else st
