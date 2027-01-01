"""Claude: direct.md lower bound (both t late), point scan in engine2 (own code, measure from the text).
Masses (scaled; engine units multiply by q): p at 0, j at pi+t, J at pi/2+t; mu at pi+v (1/s on [a,b], 1 on [C,R]);
nu at t+v (1/c on [R,G], modes -1, 0); unit density at pi-v on [A,B]. Exact down split Z (left), rest (right).
Checks: total mass = q * answer; every permitted interval (late both) has |S| <= 1 (tight ones listed)."""

import sys

from flint import arb, ctx
from mpmath import mp

import engine2 as E
from direct_cons import mode_of, solve

ctx.prec = 160


def A_(v):
    return arb(mp.nstr(v, 45))


def measure(g):
    q, t, s, c = g["q"], g["t"], g["s"], g["c"]
    C = lambda v: lambda kk, v=v: v
    atoms = [(C(arb(0)), C(q * g["p"]), "p0"), (C(E.PI + t), C(q * g["j"]), "j")]
    if g["mode"] >= 2:
        atoms.append((C(E.PI / 2 + t), C(q * g["J"]), "J"))
    bands = [(C(E.PI + g["a"]), C(E.PI + g["b"]), C(q / s), "Mab")]
    if g["mode"] <= 3:
        bands.append((C(E.PI + g["C"]), C(E.PI + g["R"]), C(q), "MCR"))
    if g["mode"] <= 0:
        bands.append((C(t + g["R"]), C(t + g["G"]), C(q / c), "Q"))
    if g["mode"] != 5:
        bands.append((C(E.PI - g["B"]), C(E.PI - g["A"]), C(q), "L"))
    if SPLIT > 1:  # cut every band into SPLIT equal sub-bands (partial band sums become interval sums)
        nb = []
        for x0, x1, rho, tag in bands:
            a0, a1 = x0(None), x1(None)
            for i in range(SPLIT):
                nb.append((C(a0 + (a1 - a0) * i / SPLIT), C(a0 + (a1 - a0) * (i + 1) / SPLIT), rho, f"{tag}{i}"))
        bands = nb
    return atoms, bands


SPLIT = int(__import__("os").environ.get("SPLIT", "1"))
NAMES = ["q", "t", "s", "c", "p", "j", "J", "a", "b", "C", "R", "G", "A", "B", "H", "Z", "ans", "x", "y"]


def quantities(kk):
    md = mode_of(kk)
    S, _ = solve(kk, md)
    g = {nm: A_(S[nm]) for nm in NAMES}
    g["mode"] = md
    return g


def lists(g):
    k = arb(0)  # functions ignore k
    atoms, bands = measure(g)
    thr = {"L": [(g["t"], g["t"])], "R": [(g["t"], g["t"])]}
    kk = A_(mp.mpf(0)) + g["s"] / g["c"]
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
                # both t late: without down, nothing up to and including t; with down, any suffix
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
    return g["mode"], worst, Wd, float(down.mid()), out, (len(L), len(R))


if __name__ == "__main__":
    for kk in sys.argv[1:] or [
        ".23321",
        ".24",
        ".26",
        ".29",
        ".31",
        ".33",
        ".343",
        ".345",
        ".34695",
    ]:
        md, worst, Wd, down, out, nn = scan(kk)
        print(
            f"k={kk} mode={md} max|S|-1={worst - 1:.3e} W-q*ans={Wd:.1e} down={down:.5f} sizes={nn} "
            f"tight={len(out)}",
            flush=True,
        )
        for o in out[:8]:
            print("   ", o)


# ------------------------------------------------------------------ box certificate (both t late)
# main rows per mode and side (element tag sets, in list order), from the first main band through the after-atom;
# the suffix with down from each of their starts is a unit vector by direct_lower_sym (proved), unit bands propagate
# it, the right density-1/s band (MabN) is covered by convexity (direct_kraw 'conv': s + (b-a)/2 < 1).
MAIN = {("L", -1): ["LN", "j"], ("L", 0): ["MabP", "LN", "j"], ("L", 1): ["MabP", "LN", "j"],
        ("L", 2): ["MabP", "LN", "J", "j"], ("L", 3): ["MabP", "LN", "J", "j"], ("L", 4): ["MabP", "LN", "J", "j"],
        ("L", 5): ["MabP", "J", "j"],
        ("R", -1): ["MCRN", "QQ", "p0"], ("R", 0): ["MabN", "MCRN", "QQ", "p0"], ("R", 1): ["MabN", "MCRN", "p0"],
        ("R", 2): ["MabN", "MCRN", "p0"], ("R", 3): ["MabN", "MCRN", "p0", "J"], ("R", 4): ["MabN", "p0", "J"],
        ("R", 5): ["MabN", "p0", "J"]}
# the tangent X of the suffix that starts at the after-atom (direct_lower_sym names): left F, right G
AFTER_TAN = {"L": "F", "R": "G"}


def _tag(e):
    tg = sorted(x for x in e.tags if x not in ("LATE", "EARLY"))
    return "+".join(tg)


def measure_box(gm, gb, km):
    P = lambda nm: (lambda kk, nm=nm: gm[nm] if kk is km else gb[nm])
    q, t, s, c = P("q"), P("t"), P("s"), P("c")
    mode = gb["mode"]
    atoms = [(lambda kk: arb(0), lambda kk: q(kk) * P("p")(kk), "p0"),
             (lambda kk: E.PI + t(kk), lambda kk: q(kk) * P("j")(kk), "j")]
    if mode >= 2:
        atoms.append((lambda kk: E.PI / 2 + t(kk), lambda kk: q(kk) * P("J")(kk), "J"))
    bands = [(lambda kk: E.PI + P("a")(kk), lambda kk: E.PI + P("b")(kk), lambda kk: q(kk) / s(kk), "Mab")]
    if mode <= 3:
        bands.append((lambda kk: E.PI + P("C")(kk), lambda kk: E.PI + P("R")(kk), q, "MCR"))
    if mode <= 0:
        bands.append((lambda kk: t(kk) + P("R")(kk), lambda kk: t(kk) + P("G")(kk), lambda kk: q(kk) / c(kk), "Q"))
    if mode != 5:
        bands.append((lambda kk: E.PI - P("B")(kk), lambda kk: E.PI - P("A")(kk), q, "L"))
    return atoms, bands


LHI = 1  # control: |S| * LHI < 1 on the strictly tested intervals; LHI > 1 must fail somewhere


def lower_box(mode, gm, gb, relax=(), order_hint=None):
    """order_hint(side, prev, elem) -> True: elem follows prev (an order decided by a switch quantity's sign)."""
    km, kb = gm["k"], gb["k"]
    for nm in ("p", "j", "Z"):
        if not (gb[nm] > 0):
            return f"mass {nm}"
    if mode >= 2 and not (gb["J"] > 0 or ("mass J" in relax and gb["J"] > -1e-9)):
        return "mass J"  # relaxed: J = 2z >= 0 on the incoming side of switch 2
    atoms, bands = measure_box(gm, gb, km)
    thr = {"L": [(gm["t"], gb["t"])], "R": [(gm["t"], gb["t"])]}
    try:
        L0, R0, W0 = E.build(km, kb, atoms, bands, arb(0), thr, order_hint=order_hint)
        down = -R0[-1].vec[1]
        if not (down - gb["Z"] > 0):
            return "down split"
        L, R, W = E.build(km, kb, atoms, bands, gb["Z"], thr, order_hint=order_hint)
    except ValueError as ex:
        return f"build {ex}"
    if not (W - gb["q"] * gb["ans"]).contains(0):
        return "W mismatch"
    for side, lst in (("L", L), ("R", R)):
        tags = [_tag(e) for e in lst]
        want = MAIN[(side, mode)]
        # locate the main run: elements whose tag is in want, contiguous; split bands repeat their tag
        idx = [i for i, tg in enumerate(tags) if tg in want]
        if not idx or idx != list(range(idx[0], idx[-1] + 1)):
            return f"main run {side} {tags}"
        seq = []
        for i in idx:
            if not seq or seq[-1] != tags[i]:
                seq.append(tags[i])
        if seq != want:
            return f"main order {side} {seq} vs {want}"
        i_after = idx[-1]
        if lst[i_after].kind != "atom":
            return f"after not atom {side}"
        up = list(range(1, idx[0]))
        # up band (left, reflected [C, R] with density s): chord argument, as in thin_lower
        if up:
            if [tags[m] for m in up] != ["MCRP"] * len(up):
                return f"up tags {side} {[tags[m] for m in up]}"
            w_lo, w_hi = lst[up[0]].phi_lo, lst[up[-1]].phi_hi
            th0 = lst[idx[0]].phi_lo - w_hi
            # th0 >= 0 may be decided by a switch quantity's sign (the touching order of order_hint)
            th0_ok = th0 >= 0 or ("up th0" in relax and th0 > -1e-6)
            if not (gb["s"] <= 1 and th0_ok and th0 + (w_hi - w_lo) / 2 <= E.PI / 2):
                return f"up bound {side}"
        # after the after-atom: x >= 0, y <= 0 for every later element; V' = e_X - v_after, |V'| <= 1
        for m in range(i_after + 1, len(lst) - 1):
            if not (lst[m].phi_lo >= E.PI / 2 and lst[m].phi_hi <= E.PI):
                # J at pi/2 + t with the Q normal is exactly horizontal on the right: (cJ, 0), J > 0
                if not (side == "R" and lst[m].kind == "atom" and _tag(lst[m]) == "J" and lst[m].vec[1].contains(0)
                        and (gb["J"] > 0 or "mass J" in relax)):
                    # relaxed: the element's exact angle lies in [pi/2, pi] by a switch quantity's sign
                    near = lst[m].phi_lo > E.PI / 2 - 1e-6 and lst[m].phi_hi < E.PI + 1e-6
                    if not (f"down {side} {_tag(lst[m])}" in relax and near):
                        return f"down signs {side} {m} {_tag(lst[m])}"
        X = gb[AFTER_TAN[side]] if not (side == "R" and mode >= 3) else gb["G"]
        va = lst[i_after].vec
        Vx, Vy = X.cos() - va[0], -X.sin() - va[1]
        v2 = Vx * Vx + Vy * Vy
        if not (v2 <= 1):
            # equality only where the deleted force vanishes (switches); else must be strict
            if f"Vprime {side}" not in relax:
                return f"Vprime {side} {(v2 - 1).str(5)}"
        if side == "R" and not (gb["conv"] > 0 if "conv" in gb else True):
            return "convexity"
        skip = lambda i, j, l, has_down, i0=idx[0], ia=i_after, up=up: has_down and (i0 <= i or i in up)
        ok, why, _ = E.check(lst, arb(1), arb(LHI), late_upto=gm["t"], skip_family=False, skip=skip)
        if not ok:
            return f"late {side} {why}"
    return "ok"


def lower_point(kk):
    import direct_kraw as DK
    from mpmath import mpf

    md = mode_of(kk)
    st, gm, gb = DK.enclose(mpf(kk), mpf(kk) + mpf("1e-9"), md)
    return lower_box(md, gm, gb) if st == "ok" else st
