"""Claude: certificates for bridge.md modes 20 and 21 per k-box (bridge_upper system), adapted from rt3_slope_escape
and rt3_slope_lower (RT3 slope.md, already cold-checked; mode 21 is that shape).
Escape: path O, I, V, T, K (20: K = T + f e_tau; 21: K = T), tangent at alp to the radius s arc about
I + (-kH, -kD), tangent at bet to E. Tight angles (bridge.md 'Escape'): u = 0 (K, V, E), pi + t (O, E, T),
t + v on [alp, bet] (E, arc, I), and in 20 u = pi/2 + t (O, E, I) where D/s + H/c = 1 is an equation; each is an
equation of the mode at the root (checked to 1e-40 by identities()). Elsewhere fixed triples and sine interpolation.
Lower bound (both t late): masses p at 0, cG at pi + t, qJ at pi/2 + t (20), density s on t + [alp, bet], left down
g. Tight suffixes (bridge.md 'Lower bound'): left full (L, l), after p: e_delta (p = 2s sin(t + lam)), after J too:
|S|^2 = 1 + J(J - 2 sin(e - delta)) (hand test J <= 2 sin(e - delta), the incoming switch-20 quantity), inside the
band convexity (c + (bet - alp)/2 < 1), after it e_gam; right full (L, -l), after p: (p + A, kp - a) = e_tau in 20
(p = 2c sin(alp - e)), in 21 |(p + A, kp - a)|^2 - 1 = (p/c^2)(p - 2c sin(alp - e)) <= 0 (hand test, the incoming
switch-21 quantity); then e_v on the band, e_bet; later elements in the closed quadrant. Intervals without down:
strict engine2 tests."""

import sys

from flint import arb, ctx
from mpmath import mp, mpf

import bridge_upper as BU
import engine2 as E2
import rt3_slope_escape as RE

ctx.prec = 160
PI = arb.pi()
rot, f_val = RE.rot, RE.f_val


def setup(k0, k1, mode):
    kb, K = BU.krawczyk(k0, k1, mode)
    if K is None:
        return None
    kmf = (mpf(k0) + mpf(k1)) / 2
    km = arb(mp.nstr(kmf, 48))
    Pb = BU.derived(kb, K, mode)
    Pm = BU.derived(km, [arb(mp.nstr(v, 48)) for v in BU.point(kmf, mode)], mode)
    return kb, km, Pb, Pm


def order_tests(P, mode):
    t, lam, dl, gam, alp, bet, e = (
        P["t"],
        P["lam"],
        P["delta"],
        P["gam"],
        P["alp"],
        P["bet"],
        P["e"],
    )
    T = {
        "0<lam": lam > 0,
        "lam<t": lam < t,
        "t<delta": dl > t,
        "delta<e": dl < e,
        "e<gam": gam > e,
        "gam<alp": gam < alp,
        "alp<bet": alp < bet,
        "bet<pi/2": bet < PI / 2,
        "gam+alp+t>pi": gam + alp + t > PI,
        "d>0": P["d"] > 0,
        "x>0": P["x"] > 0,
        "H>0": P["H"] > 0,
        "y>0": P["y"] > 0,
        "m>0": P["m"] > 0,
        "n>0": P["n"] > 0,
        "D>0": P["D"] > 0,
        "cosines>0": bool(
            all(P[x_] > 0 for x_ in ("L", "A", "B", "G", "l", "a", "b", "g"))
        ),
    }
    if mode == 20:
        T.update(
            {
                "f>0": P["f"] > 0,
                "J>0": P["J"] > 0,
                "t<tau": P["tau"] > t,
                "tau<e": P["tau"] < e,
            }
        )
    return T


def escape(kb, P, mode, nsub=48, relax=()):
    pts, N3, t, cen, U = RE.geometry(kb, P)
    pts["K"] = (P["Kx"], P["Ky"]) if mode == 20 else pts["T"]
    alp, bet = P["alp"], P["bet"]
    tight = {
        "0": (arb(0), ("K", "V", "E")),
        "pi+t": (PI + t, ("O", "E", "T")),
        "t+a": (t + alp, ("E", "Ua", "I")),
        "t+b": (t + bet, ("E", "Ub", "I")),
    }
    ties = {
        "0": [{"K", "T"} if mode == 21 else {"K"}, {"V"}, {"O", "E"}],
        "pi+t": [{"O"}, {"E", "O"}, {"T"}],
        "t+a": [{"E"}, {"Ua", "K"} | ({"T"} if mode == 21 else set()), {"I"}],
        "t+b": [{"E"}, {"Ub", "E"}, {"I"}],
    }
    if mode == 20:
        tight["pi/2+t"] = (PI / 2 + t, ("O", "E", "I"))
        ties["pi/2+t"] = [{"O", "E"}, {"E"}, {"I"}]  # the first normal is vertical there: O, E tie

    def is_tight_triple(tag, tri):
        return all(tri[i] in ties[tag][i] for i in range(3))

    def ok_interval(u0, u1, tag0, tag1, depth=0):
        if not ((u1 - u0) < PI):
            return False
        um = (u0 + u1) / 2
        tri = []
        for i in range(3):
            nn = rot(N3[i], um)
            tri.append(
                max(
                    pts,
                    key=lambda nm: float(
                        (nn[0] * pts[nm][0] + nn[1] * pts[nm][1]).mid()
                    ),
                )
            )
        tri = tuple(tri)

        def end_ok(u, tag):
            if tag is not None and is_tight_triple(tag, tri):
                return True
            return bool(f_val(N3, pts, tri, u) - 1 > 0)

        if end_ok(u0, tag0) and end_ok(u1, tag1):
            return True
        for tg in (tag0, tag1):
            if tg is not None:
                tt = tight[tg][1]
                e0 = (tag0 == tg) or bool(f_val(N3, pts, tt, u0) - 1 > 0)
                e1 = (tag1 == tg) or bool(f_val(N3, pts, tt, u1) - 1 > 0)
                if e0 and e1:
                    return True
        if depth > 10:
            return False
        return ok_interval(u0, um, tag0, None, depth + 1) and ok_interval(
            um, u1, None, tag1, depth + 1
        )

    marks = [
        (arb(0), "0"),
        (t + alp, "t+a"),
        (t + bet, "t+b"),
        (PI + t, "pi+t"),
        (2 * PI, "0"),
    ]
    if mode == 20:
        marks.append((PI / 2 + t, "pi/2+t"))
    marks.sort(key=lambda m_: float(m_[0].mid()))
    for (u0, g0), (u1, g1) in zip(marks, marks[1:]):
        if g0 == "t+a" and g1 == "t+b":
            continue  # exact: (E, U(u - t), I)
        nn = max(1, int(float(((u1 - u0) / (2 * PI)).mid()) * nsub))
        grid = [u0 + (u1 - u0) * i / nn for i in range(nn + 1)]
        for i in range(nn):
            if not ok_interval(
                grid[i],
                grid[i + 1],
                g0 if i == 0 else None,
                g1 if i == nn - 1 else None,
            ):
                return f"fail near u={float(grid[i].mid()):.4f}..{float(grid[i + 1].mid()):.4f}"
    if mode == 21 and not (
        f_val(N3, pts, ("O", "E", "I"), PI / 2 + t) - 1 > 0 or "bottom" in relax
    ):
        return "bottom D/s + H/c"
    return "ok"


def build(kb, km, Pb, Pm, mode):
    sel = lambda nm: lambda kk: Pm[nm] if kk is km else Pb[nm]
    PP = lambda kk: Pm if kk is km else Pb
    atoms = [
        (lambda kk: arb(0), sel("p"), "p"),
        (lambda kk: E2.PI + kk.atan(), lambda kk: PP(kk)["c"] * PP(kk)["G"], "aG"),
    ]
    if mode == 20:
        atoms.append(
            (
                lambda kk: E2.PI / 2 + kk.atan(),
                lambda kk: PP(kk)["s"] * PP(kk)["c"] * PP(kk)["J"],
                "J",
            )
        )
    bands = [
        (
            lambda kk: kk.atan() + sel("alp")(kk),
            lambda kk: kk.atan() + sel("bet")(kk),
            lambda kk: PP(kk)["s"],
            "B",
        )
    ]
    tm, tbx = km.atan(), kb.atan()
    return E2.build(km, kb, atoms, bands, Pb["g"], {"L": [(tm, tbx)], "R": [(tm, tbx)]})


LHI = 1  # control


def lower(kb, km, Pb, Pm, mode, relax=()):
    try:
        left, right, W = build(kb, km, Pb, Pm, mode)
    except ValueError as ex:
        return f"build {ex}"
    if not (W - Pb["E"]).contains(0):
        return "W != E"
    tg = lambda lst: [
        sorted(x_ for x_ in e.tags if x_ not in ("LATE", "EARLY")) for e in lst
    ]
    expL = (
        [["p"], ["J"], ["BN"], ["aG"], ["down"]]
        if mode == 20
        else [["p"], ["BN"], ["aG"], ["down"]]
    )
    expR = (
        [["aG"], ["p"], ["BQ"], ["J"], ["BP"], ["down"]]
        if mode == 20
        else [["aG"], ["p"], ["BQ"], ["BP"], ["down"]]
    )
    if tg(left) != expL or tg(right) != expR:
        return f"order {tg(left)} {tg(right)}"
    iaG = expL.index(["aG"])
    skipL = lambda i, j, lst, hd: hd and i <= iaG
    iJ = 3  # 20: from J = e_bet; 21: from BP = e_bet (the band ends at bet)
    # with down: full, from p, from BQ tight (identities); from iJ on every element lies in the closed quadrant
    # [pi/2, pi] (J exactly horizontal), so those suffixes are componentwise below S(iJ) = e_bet
    skipR = lambda i, j, lst, hd: hd and (i in (0, 1, 2) or i >= iJ)
    t = km.atan()
    okL, iL, _ = E2.check(
        left, W, W * arb(LHI), late_upto=t, skip_family=False, skip=skipL
    )
    if not okL:
        return f"left {iL}"
    okR, iR, _ = E2.check(
        right, W, W * arb(LHI), late_upto=t, skip_family=False, skip=skipR
    )
    if not okR:
        return f"right {iR}"
    P = Pb
    c, s, G, A, B, a, b, g, k = (
        P["c"],
        P["s"],
        P["G"],
        P["A"],
        P["B"],
        P["a"],
        P["b"],
        P["g"],
        kb,
    )
    e, dl = P["e"], P["delta"]
    Y = k * (A - B) - (b - a)
    Z = -right[-1].vec[1]
    for m_ in range(iJ, len(right) - 1):
        el = right[m_]
        if mode == 20 and m_ == iJ:
            if not (el.vec[1].contains(0) and (el.vec[0] >= 0 or "J>0" in relax) and el.tags & {"J"}):  # vec[0] = J (switch 21 sign)
                return "J horizontal R"
        elif not (el.phi_lo >= PI / 2 and el.phi_hi <= PI):
            return "closed quadrant R"
    hand = {
        "c+(bet-alp)/2<1": c + (P["bet"] - P["alp"]) / 2 < 1,
        "Z>0": Z > 0,
        "Z<b": b - Z > 0,
        "p>A": P["p"] > A,
        "E<.869": P["E"] < arb("0.869"),
    }
    if mode == 20:
        hand["J <= 2 sin(e - delta)"] = (
            2 * (e - dl).sin() - P["J"] >= 0
        ) or "J2sin" in relax
        hand["without-down L: (G+A)^2+(Y+sJ)^2<1"] = (G + A) ** 2 + (
            Y + s * P["J"]
        ) ** 2 < 1
    else:
        hand["p <= 2c sin(alp - e)"] = (
            2 * c * (P["alp"] - e).sin() - P["p"] >= 0
        ) or "p2c" in relax
        hand["without-down L: (G+A)^2+Y^2<1"] = (G + A) ** 2 + Y**2 < 1
    hand["without-down R: (p+A)^2+(pk+b-a)^2<1"] = (P["p"] + A) ** 2 + (
        P["p"] * k + b - a
    ) ** 2 < 1
    bad = [nm for nm, v in hand.items() if not v]
    return "ok" if not bad else "hand " + ",".join(bad)


def box_ok(k0, k1, mode, relax=()):
    S = setup(k0, k1, mode)
    if S is None:
        return "krawczyk"
    kb, km, Pb, Pm = S
    bad = [nm for nm, v in order_tests(Pb, mode).items() if not v and nm not in relax]
    if bad:
        return "tests " + ",".join(bad)
    r = escape(kb, Pb, mode, relax=relax)
    if r != "ok":
        return "escape " + r
    r = lower(kb, km, Pb, Pm, mode, relax)
    return r if r == "ok" else "lower " + r


def identities(kf, mode):
    """the tight escape values and the tight suffixes at a 50-digit root (each an equation of the mode)."""
    kb = arb(kf)
    P = BU.derived(kb, [arb(mp.nstr(v, 48)) for v in BU.point(kf, mode)], mode)
    pts, N3, t, cen, U = RE.geometry(kb, P)
    pts["K"] = (P["Kx"], P["Ky"]) if mode == 20 else pts["T"]
    res = {
        "0 (K,V,E)": f_val(N3, pts, ("K", "V", "E"), arb(0)) - 1,
        "pi+t (O,E,T)": f_val(N3, pts, ("O", "E", "T"), PI + t) - 1,
        "t+a (E,Ua,I)": f_val(N3, pts, ("E", "Ua", "I"), t + P["alp"]) - 1,
        "t+b (E,Ub,I)": f_val(N3, pts, ("E", "Ub", "I"), t + P["bet"]) - 1,
    }
    for fr in ("0.2", "0.5", "0.8"):
        v = P["alp"] + (P["bet"] - P["alp"]) * arb(fr)
        pts["Uv"] = U(v)
        res[f"band {fr}"] = f_val(N3, pts, ("E", "Uv", "I"), t + v) - 1
    if mode == 20:
        res["pi/2+t (O,E,I)"] = f_val(N3, pts, ("O", "E", "I"), PI / 2 + t) - 1
    left, right, W = build(kb, kb, P, P, mode)
    Ss = lambda lst, i: (
        sum((e.vec[0] for e in lst[i:]), arb(0)),
        sum((e.vec[1] for e in lst[i:]), arb(0)),
    )
    nrm = lambda v: v[0] ** 2 + v[1] ** 2 - 1
    dl, tau = P["delta"], P["tau"]
    res["L full = (L, l)"] = abs(Ss(left, 0)[0] - P["L"]) + abs(Ss(left, 0)[1] - P["l"])
    res["R full = (L, -l)"] = abs(Ss(right, 0)[0] - P["L"]) + abs(
        Ss(right, 0)[1] + P["l"]
    )
    eS = lambda S_, ang: abs(S_[0] - ang.cos()) + abs(S_[1] + ang.sin())
    res["L after p = e_delta"] = eS(Ss(left, 1), dl)
    res["R from BQ = e_alp"] = eS(Ss(right, 2), P["alp"])
    if mode == 20:
        res["L after J: |S|^2-1 = J(J - 2 sin(e - delta))"] = nrm(Ss(left, 2)) - P["J"] * (P["J"] - 2 * (P["e"] - dl).sin())
        res["L from aG = e_gam"] = eS(Ss(left, 3), P["gam"])
        res["R from p = e_tau"] = eS(Ss(right, 1), tau)
        res["R from J = e_bet"] = eS(Ss(right, 3), P["bet"])
    else:
        res["L from aG = e_gam"] = eS(Ss(left, 2), P["gam"])
        res["R from BP = e_bet"] = eS(Ss(right, 3), P["bet"])
        res["R from p: |S|^2-1 = (p/c^2)(p - 2c sin(alp - e))"] = (
            nrm(Ss(right, 1)) - P["p"] / P["c"] ** 2 * (P["p"] - 2 * P["c"] * (P["alp"] - P["e"]).sin()))
    res["W = E"] = W - P["E"]
    res["path length = E"] = P["len"] - P["E"]
    return {nm: float(abs(v).mid()) for nm, v in res.items()}


if __name__ == "__main__":
    md = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    for kf in BU.RANGES[md]:
        print(
            "identities",
            md,
            kf,
            {k_: f"{v:.1e}" for k_, v in identities(kf, md).items()},
            flush=True,
        )
    for kf in BU.RANGES[md]:
        print(md, kf, box_ok(mpf(kf), mpf(kf) + mpf("1e-7"), md), flush=True)
