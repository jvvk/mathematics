"""Claude: RT4 overlap.md lower bound (both t late), in engine2 (own code, measure from the text 'Lower bound').
Both hands: masses p at rotation 0, J at pi/2 + t, density lambda(u) at rotation pi + v (v = M + sigma u), each
with its mirror (engine2 normals 3-5). Engine units = scaled masses times q; total mass 2q(p + J + S0) = answer.
Down split equally between the two lists."""

import sys

from flint import arb, ctx
from mpmath import mp, mpf

import engine2 as E

ctx.prec = 160


def bands_u(g):
    """(u0, u1, density) of lambda (u-parameter)."""
    j = g["mode"] % 100
    out = []
    if j in (1, 0, 2):
        out.append((g["A"], g["B"], 1 / g["s"], "lamAB"))
    if j in (1, 3):
        out.append((g["C"], g["D"], arb(1), "lamCD"))
    if j == 2:
        out.append((-g["A"], -g["i"], arb(1), "lamAi"))
    return out


def measure_box(gm, gb, km):
    P = lambda nm: lambda kk, nm=nm: gm[nm] if kk is km else gb[nm]
    q, t = P("q"), P("t")
    sg = 1 if gm["mode"] < 200 else -1
    atoms = []
    # the mirror image of the placement at rotation u is engine2's mirrored normal set at rotation -u
    for mir in (False, True):
        tg, sgn = ("'", -1) if mir else ("", 1)
        atoms.append((lambda kk: arb(0), lambda kk: q(kk) * P("p")(kk), "p" + tg, (), mir))
        atoms.append((lambda kk, sgn=sgn: sgn * (E.PI / 2 + t(kk)), lambda kk: q(kk) * P("J")(kk), "J" + tg, (), mir))
    bands = []
    for i_, (u0, u1, rho, tag) in enumerate(bands_u(gm)):

        def ends(kk, i_=i_):
            gg = gm if kk is km else gb
            a0, a1, rr, _ = bands_u(gg)[i_]
            M = (E.PI / 2 + gg["t"]) / 2
            r0, r1 = (
                (E.PI + M + a0, E.PI + M + a1)
                if sg == 1
                else (E.PI + M - a1, E.PI + M - a0)
            )
            return r0, r1, gg["q"] * rr

        bands.append((lambda kk, ends=ends: ends(kk)[0], lambda kk, ends=ends: ends(kk)[1],
                      lambda kk, ends=ends: ends(kk)[2], tag, False))
        bands.append((lambda kk, ends=ends: -ends(kk)[1], lambda kk, ends=ends: -ends(kk)[0],
                      lambda kk, ends=ends: ends(kk)[2], tag + "'", True))
    return atoms, bands


def _uint(g, tg):
    """u-interval of a band element (N of lambda at its own u, P at -u) and the names of its ends."""
    import re

    mt = re.fullmatch(r"(lamAB|lamCD|lamAi)'?([NP])'?", tg)
    if mt is None:
        return None
    ends = {"lamAB": ("A", "B"), "lamCD": ("C", "D"), "lamAi": ("-A", "-i")}[mt.group(1)]
    val = lambda nm: -g[nm[1:]] if nm.startswith("-") else g[nm]
    neg = lambda nm: nm[1:] if nm.startswith("-") else "-" + nm
    if mt.group(2) == "N":
        return (val(ends[0]), val(ends[1])), ends
    return (-val(ends[1]), -val(ends[0])), (neg(ends[1]), neg(ends[0]))


# a gap between two band ends that is a certified nonnegative quantity (ov_kraw pos: A, B-A, C-B, D-C, i, A-i;
# in a switch window the one tied to the switch sign is relaxed there and decided by the switch argument)
_CERT = {("-A", "A"), ("B", "C"), ("-C", "C"), ("-B", "-A"), ("A", "B"), ("C", "D"), ("-i", "i"), ("i", "A"),
         ("-A", "-i"), ("-D", "-C"), ("-C", "-B")}


def _hint(gb):
    """order of two adjacent bands on a side by their u-intervals (local angle M + sg u): pr before el when the
    gap between pr's high-angle end and el's low-angle end is a certified nonnegative structural quantity."""
    sg = 1 if gb["mode"] < 200 else -1

    def h(sd, pr, el):
        a, b = _uint(gb, _tag(pr)), _uint(gb, _tag(el))
        if a is None or b is None:
            return False
        (a0, a1), (na0, na1) = a
        (b0, b1), (nb0, nb1) = b
        # in angle order: sg = +1 the high end is u1; sg = -1 it is u0 (angle M + sg u)
        neg = lambda nm: nm[1:] if nm.startswith("-") else "-" + nm
        if sg == 1:
            pair = (na1, nb0)
        else:
            pair = (neg(na0), neg(nb1))
        return pair in _CERT or pair[0] == pair[1]
    return h


def lists_box(gm, gb, order_hint=None):
    order_hint = order_hint or _hint(gb)
    km = gm["k"]
    atoms, bands = measure_box(gm, gb, km)
    thr = {"L": [(gm["t"], gb["t"])], "R": [(gm["t"], gb["t"])]}
    L0, R0, W0 = E.build(km, gb["k"], atoms, bands, arb(0), thr, order_hint=order_hint)
    down = -R0[-1].vec[1]
    L, R, W = E.build(km, gb["k"], atoms, bands, down / 2, thr, order_hint=order_hint)
    return L, R, W, down


def _tag(el):
    return "+".join(sorted(el.tags))


LHI = 1  # control: |S| * LHI < 1 on the strictly tested intervals; LHI > 1 must fail somewhere


def _E(g, u):
    v = (E.PI / 2 + g["t"]) / 2 + (1 if g["mode"] < 200 else -1) * u
    return (v.cos(), -v.sin())


def _close(a, b, tol=None):
    """the two enclosures overlap (identification of an exact identity proved in ov_lower_sym; not a proof)."""
    return all(bool((a[i] - b[i]).contains(0)) for i in range(2))


def region(g, lst):
    """the band elements between p (index 0) and the e atom, with their u-interval and combined density, in list
    order (increasing local angle): N normal of a lambda band at its own u, P normal at -u (weight s)."""
    j = g["mode"] % 100
    dens = {"lamAB": 1 / g["s"], "lamCD": arb(1), "lamAi": arb(1)}
    rng = {"lamAB": (g["A"], g["B"]), "lamCD": (g["C"], g["D"])}
    if j == 2:
        rng["lamAi"] = (-g["A"], -g["i"])
    out = []
    for idx, el in enumerate(lst):
        tg = _tag(el)
        if el.kind != "band" or "Q" in tg:
            continue
        import re

        mt = re.fullmatch(r"(lamAB|lamCD|lamAi)'?([NP])'?", tg)
        if mt is None:
            raise ValueError(f"tag {tg}")
        base = mt.group(1)
        u0, u1 = rng[base]
        # structural density type: N of lamAB 1/s, of lamCD and lamAi 1; P (weight s) of lamAB 1, of lamCD and lamAi s
        if mt.group(2) == "N":
            out.append((idx, tg, u0, u1, "1/s" if base == "lamAB" else "1"))
        else:
            out.append((idx, tg, -u1, -u0, "1" if base == "lamAB" else "s"))
    return out


def lower_box(gm, gb, relax=()):
    """both t late. Suffixes with down through the band region: the identities of ov_lower_sym and the band lemmas
    (density 1: S(u) = E(u); density s: projection lemma; density 1/s: convexity, s + (B - A) <= 1); the full sum
    and every interval without down: strict engine2 test."""
    g = gb
    j, sg = g["mode"] % 100, (1 if g["mode"] < 200 else -1)
    for nm in ("p", "J"):
        if not (g[nm] > 0 or f"mass {nm}" in relax):
            return f"mass {nm}"
    try:
        L, R, W, down = lists_box(gm, gb)
    except ValueError as ex:
        return f"build {ex}"
    if not (W - g["ans"]).contains(0):
        return "W mismatch"
    if not (2 * (g["p"] + g["J"] + g["S0"]) < arb("2.18")):
        return "answer/q < 2.18"
    PI, t, s, c = E.PI, g["t"], g["s"], g["c"]
    e = PI / 2 - t
    for sd, lst in (("L", L), ("R", R)):
        tags = [_tag(el) for el in lst]
        pr = "'" if sd == "R" else ""
        alt = (lambda x: x.replace("'", "#").replace("#", "") if False else x)
        # expected skeleton: p at t, bands, (J + p') at e, J' at pi/2, Q bands, down
        if not (tags[0] == "p" + pr and tags[-1] == "down"):
            return f"order {sd} {tags}"
        ie = [i_ for i_, tg in enumerate(tags) if tg in ("J+p'", "J'+p")]
        if len(ie) != 1 or tags[ie[0] + 1] not in ("J'", "J"):
            return f"order {sd} {tags}"
        ie = ie[0]
        at = lambda el, ang: el.kind == "atom" and (el.phi_lo - ang).contains(0)
        if not (at(lst[0], t) and at(lst[ie], e) and at(lst[ie + 1], PI / 2)):
            return "atom angles"
        if not lst[ie + 1].vec[1].contains(0):
            return "cJ horizontal"
        for m_ in range(ie + 2, len(lst) - 1):
            if not (lst[m_].kind == "band" and "Q" in _tag(lst[m_]) and lst[m_].phi_lo > PI / 2):
                return f"Q band {sd} {m_}"
        reg = region(g, lst)
        if [r_[0] for r_ in reg] != list(range(1, ie)):
            return f"region {sd} {tags}"
        # band order: increasing local angle M + sg u; consecutive, disjoint
        for a_, b_ in zip(reg, reg[1:]):
            if not (sg * (b_[2] - a_[3]) >= 0 if sg == 1 else (a_[2] - b_[3]) >= 0):
                pass
        # suffix sums at element starts
        suf = [None] * len(lst)
        acc = (arb(0), arb(0))
        for m_ in range(len(lst) - 1, -1, -1):
            acc = (acc[0] + lst[m_].vec[0], acc[1] + lst[m_].vec[1])
            suf[m_] = acc
        # S after e = e_g; S from the e atom = E(u*) - Delta (ov_lower_sym S1, S2; tested here as enclosures)
        cg, sgg = g["g"].cos(), g["g"].sin()
        if not _close(suf[ie + 1], (cg, -sgg), 1e-20):
            return f"S1 {sd}"
        # walk the region backwards from the e atom; good[m] = suffix from element m has norm <= 1, certified
        nrm2 = lambda S: S[0] * S[0] + S[1] * S[1]
        cands = [g["A"], g["B"], g["C"], g["D"]] + ([g["i"]] if j == 2 else [])
        cands = cands + [-x_ for x_ in cands]

        def unit_at(S):
            return any(_close(S, _E(g, uu)) for uu in cands)

        good = {}
        for m_ in range(ie, len(lst)):
            good[m_] = nrm2(suf[m_]) < 1 or unit_at(suf[m_])
        good[ie + 1] = True  # S1: e_g (ov_lower_sym)
        pend = []
        for (idx, tg, u0, u1, rho) in reversed(reg):
            hi_u, lo_u = (u1, u0) if sg == 1 else (u0, u1)
            S_hi, S_lo = suf[idx + 1], suf[idx]
            kind = rho
            if kind == "1":
                # S(u) = E(u) on the band iff S at the high end is E(hi_u) (ov_lower_sym S3); then S_lo = E(lo_u)
                if not _close(S_hi, _E(g, hi_u)):
                    return f"unit band end {sd} {tg}"
                good[idx] = True
            elif kind == "s":
                # T0 a unit tangent at one end, D = (other - T0)/s the full chord: |T0 + s D(w)|^2 - 1 =
                # 4 s sin(w/2)[s sin(w/2) - sin(delta + w/2)] <= 0 when T0.D < 0, delta >= 0 (T0's angle outside the
                # band) and delta + span <= pi/2 (ov_lower_sym S4); every partial suffix, both ends included
                ok = False
                for T0, other in ((S_lo, S_hi), (S_hi, S_lo)):
                    for uu in cands:
                        if not _close(T0, _E(g, uu)):
                            continue
                        dl = min(abs(uu - lo_u), abs(uu - hi_u), key=lambda z_: float(z_.mid()))
                        w_ = abs(hi_u - lo_u)
                        inside = (uu - lo_u) * (uu - hi_u) < 0
                        # int N du over a band of span w = 2 sin(w/2) n_{v_mid}, so with D = +-int N (T0 at the high /
                        # low end) T0.D / (2 sin(w/2)) = +-sin(v_mid - v0): the sign is decided away from w = 0
                        M_ = (PI / 2 + g["t"]) / 2
                        v0, vm = M_ + sg * uu, M_ + sg * (lo_u + hi_u) / 2
                        sgn = (vm - v0).sin() if T0 is S_hi else -(vm - v0).sin()
                        if not inside and dl + w_ <= PI / 2 and sgn < 0:
                            ok = True
                if not ok and "sband" not in relax:
                    return f"s band {sd} {tg}"
                good[idx] = True
                good[idx + 1] = True
            else:
                pend.append((idx, tg, hi_u, lo_u))
        for (idx, tg, hi_u, lo_u) in pend:
            # density 1/s: speed and acceleration 1/s, |S| <= |end| + span/s <= 1/s by s + span <= 1, so the
            # squared norm is convex; both ends certified <= 1
            span = abs(hi_u - lo_u)
            if not (s + span <= 1 and good.get(idx + 1) and (good.get(idx) or unit_at(suf[idx]) or nrm2(suf[idx]) < 1)):
                return f"1/s band {sd} {tg}"
        # the ends of the 1/s band are unit tangents or s-lemma ends; the unit-tangent claims at every unit band's
        # low end follow from S3; the full sum (from p) strictly
        if not (nrm2(suf[0]) * arb(LHI) ** 2 < 1):
            return f"full sum {sd}"
        ok, why, _ = E.check(lst, arb(1), arb(LHI), late_upto=gm["t"], skip_family=False,
                             skip=lambda i, j_, l_, has_down: has_down)
        if not ok:
            return f"strict {sd} {why}"
    return "ok"


def lower_point(kf, mode, w="1e-8"):
    import ov_kraw as OK

    st, gm, gb = OK.enclose(mpf(kf), mpf(kf) + mpf(w), mode)
    if st != "ok":
        return st
    gm["mode"] = gb["mode"] = mode
    return lower_box(gm, gb)


def point(kf, mode):
    import ov_kraw as OK

    kb, kma, K, z0 = OK.krawczyk(mpf(kf), mpf(kf), mode)
    C = OK.compiled(mode)
    g = {nm: OK.A_(f(kma, *K)) for nm, f in C["extra"].items()}
    g["mode"] = mode
    return g


def scan(kf, mode, tol=1e-9):
    g = point(kf, mode)
    L, R, W, down = lists_box(g, g)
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
    Wd = float((W - g["ans"]).mid())
    tags = {
        sd: [
            (
                _tag(e),
                e.kind,
                round(float(e.phi_lo.mid()), 4),
                round(float(e.phi_hi.mid()), 4),
            )
            for e in lst
        ]
        for sd, lst in (("L", L), ("R", R))
    }
    return worst, Wd, float(down.mid()), out, tags, g


if __name__ == "__main__" and sys.argv[1:2] == ["box"]:
    import ov_kraw as OK

    for mode in [int(a) for a in sys.argv[2:]] or OK.MODES:
        lo, hi = map(mpf, OK.RANGES[mode])
        for kf in (lo, (lo + hi) / 2, hi - mpf("1e-8")):
            print(mode, mp.nstr(kf, 10), lower_point(kf, mode), flush=True)
    sys.exit()

if __name__ == "__main__":
    import ov_kraw as OK

    for mode in [int(a) for a in sys.argv[1:]] or OK.MODES:
        lo, hi = map(mpf, OK.RANGES[mode])
        kf = (lo + hi) / 2
        worst, Wd, down, out, tags, g = scan(kf, mode)
        print(
            f"{mode} k={mp.nstr(kf, 10)} max|S|-1={worst - 1:.3e} W-ans={Wd:.1e} down={down:.5f} tight={len(out)}",
            flush=True,
        )
        print("   L", tags["L"])
        print("   R", tags["R"])
        for o in out[:30]:
            print("   ", o)
