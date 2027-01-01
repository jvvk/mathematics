"""Claude: middle.md lower bound (both t late) on k-boxes, own code: engine2 lists of the sharp measure, the symbolic
tight family of mid_identities, and certified lemmas for the remaining with-down suffixes.
With-down suffix starting at element i of a side list (S_i = sum of elements i..end, exact down share last):
 T  S_i proved a unit vector (mid_identities) and element i an atom, or a unit-density band with S_{i+1} also unit
    (then every partial start inside the band is e_v exactly);
 A  band i followed by a unit suffix S_{i+1} = e_phi0: partial starts give S_{i+1} + chord, |.| <= 1 iff
    rho sin(u/2) <= sin(theta + u/2), theta = phi0 - w_hi (w_hi the band's upper local angle);
 D  band i with S_i = e_phi0 unit: partial starts and the start at i + 1 give S_i - chord, |.| <= 1 iff
    rho sin(u/2) <= sin(theta + u/2), theta = w_lo - phi0;
    for A and D: sin(theta + u/2)/sin(u/2) = sin(theta) cot(u/2) + cos(theta) decreases in u when theta in [0, pi],
    so theta in [0, pi] and rho sin(span/2) <= sin(theta + span/2) suffice (vector of the band at local angle phi is
    rho (sin phi, cos phi) dphi, constant rho);
 Q  every element from a reference r < i to the down has local angle in [pi/2, pi] and the down share is >= 0: S_i
    lies coordinatewise between 0 and S_r, so |S_i| <= |S_r| <= 1 (r unit, or |S_r| < 1 certified);
 otherwise the strict engine test. Intervals without down: strict engine test (t late: the first element excluded)."""

import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, ctx
from mpmath import mp, mpf

import engine2 as E
import mid_identities as MI
import mid_kraw as MK

ctx.prec = 160
PROOF = {}


def proof(m):
    """symbolic structure per side: [(kind, normalised tags, unit angle name or None, rho expr)], from mid-range k."""
    if m in PROOF:
        return PROOF[m]
    import sympy as sp

    import mid_cons as MC

    lo, hi = MC.RANGES[m]
    T = MI.tight(m, str((mpf(lo) + mpf(hi)) / 2))
    out = {}
    for side, (lst, res) in T.items():
        rows = []
        for el, (i, tags, nrm, hit) in zip(lst, res):
            if hit is not None:
                assert hit[0] != "?" and hit[1] is not None and hit[2] is not None, (
                    "unproved unit suffix",
                    m,
                    side,
                    i,
                )
            rho = None
            if el["kind"] == "band":
                e = el["e"]
                v = e["v"]
                rho = sp.simplify(e["mass"] * sp.sqrt(v[0] ** 2 + v[1] ** 2))
                if sp.simplify(sp.trigsimp(rho**2 - 1)) == 0:
                    rho = sp.Integer(1)
            rows.append(
                (el["kind"], norm_tags(tags, el["kind"]), hit[0] if hit else None, rho)
            )
        out[side] = rows
    PROOF[m] = out
    return out


def norm_tags(tags, kind):
    out = set()
    for tg in tags:
        if kind == "atom" or kind == "down":
            out.add(tg.rstrip("'").rstrip("PQN") if tg != "down" else "down")
        else:
            out.add(tg)
    return frozenset(out)


def measure(gm, gb, km, m):
    """engine2 atoms/bands; functions give midpoint values at k_mid (structure) and box values otherwise."""
    P = lambda nm: lambda kk, nm=nm: gm[nm] if kk is km else gb[nm]
    q, t, c = P("q"), P("t"), P("c")
    atoms, bands = [], []
    for mir in (False, True):
        sg = -1 if mir else 1
        atoms.append((lambda kk: arb(0), lambda kk: q(kk) * P("p")(kk), "p0", (), mir))
        atoms.append(
            (
                lambda kk, sg=sg: sg * (t(kk) + E.PI / 2),
                lambda kk: q(kk) * P("J")(kk),
                "J",
                (),
                mir,
            )
        )

        def band(u0, u1, rho, tag, mir=mir):
            if mir:
                bands.append((lambda kk: -u1(kk), lambda kk: -u0(kk), rho, tag, True))
            else:
                bands.append((u0, u1, rho, tag, False))

        d, a, b, j = P("d"), P("a"), P("b"), P("j")
        qc = lambda kk: q(kk) / c(kk)
        if m <= 2:
            band(lambda kk: E.PI + d(kk), lambda kk: E.PI + a(kk), q, "M")
            band(lambda kk: E.PI - b(kk), lambda kk: E.PI - a(kk), q, "L")
        elif m <= 4:
            band(lambda kk: E.PI + d(kk), lambda kk: E.PI + b(kk), q, "M")
        elif m == 5:
            band(lambda kk: E.PI + d(kk), lambda kk: E.PI + j(kk), q, "M")
            band(lambda kk: t(kk) + a(kk), lambda kk: t(kk) + b(kk), qc, "A")
        else:
            band(lambda kk: t(kk) + a(kk), lambda kk: t(kk) + b(kk), qc, "A")
    return atoms, bands


def lists(gm, gb, m):
    km, kb = gm["k"], gb["k"]
    atoms, bands = measure(gm, gb, km, m)
    thr = {"L": [(gm["t"], gb["t"])], "R": [(gm["t"], gb["t"])]}
    L0, R0, W = E.build(km, kb, atoms, bands, arb(0), thr)
    down = -R0[-1].vec[1]
    L, R, W = E.build(km, kb, atoms, bands, down / 2, thr)
    return L, R, W, down


def rho_val(expr, g):
    import sympy as sp

    f = sp.lambdify((MI.t,), expr, modules=[MK.ARB])
    v = f(g["t"])
    return v if isinstance(v, arb) else arb(v)


def unit_angle(name, g):
    return (
        {"zero": arb(0), "e": E.PI / 2 - g["t"]}.get(name)
        if name in ("zero", "e")
        else g[name]
    )


def lower_box(k0, k1, m, enc=None, relax=()):
    enc = enc or MK.enclose(k0, k1, m)
    if enc is None:
        return "enclosure"
    gm, gb = enc
    try:
        L, R, W, down = lists(gm, gb, m)
    except ValueError as e:
        return f"build {e}"
    # masses: p > 0; J > 0 (mode 0: J = 0 exactly, the mode's equation); densities 1 and 1/c are positive
    if not (gb["p"] > 0):
        return "mass p"
    if m not in (0, 1) and not (
        gb["J"] > 0 or "J" in relax
    ):  # modes 0, 1: J = 0 is an equation
        return "mass J"
    if not (W - gb["q"] * gb["Esc"]).contains(0):
        return "W mismatch"
    if not (down >= 0):
        return "down sign"
    P = proof(m)
    for side, lst in (("L", L), ("R", R)):
        rows = P[side]
        got = [
            (
                e.kind if e.kind != "xatom" else "atom",
                norm_tags(e.tags - {"LATE", "EARLY"}, e.kind),
            )
            for e in lst[:-1]
        ]
        want = [(kd, tg) for kd, tg, _, _ in rows[:-1]]
        if got != want:
            return f"structure {side}"
        n = len(lst)
        unit = {i: rows[i][2] for i in range(n) if rows[i][2] is not None}
        covered, cert = set(), {}
        for i in range(n - 1):
            e = lst[i]
            if i in unit and (
                e.kind == "atom" or (rows[i][3] == 1 and (i + 1) in unit)
            ):
                covered.add(i)
                continue
            if e.kind == "band":
                rho = rho_val(rows[i][3], gb)
                span = e.phi_hi - e.phi_lo
                if (i + 1) in unit:  # A
                    th = unit_angle(unit[i + 1], gb) - e.phi_hi
                    if (
                        th >= 0
                        and th <= E.PI
                        and rho * (span / 2).sin() <= (th + span / 2).sin()
                    ):
                        covered.add(i)
                        continue
                    return f"lemma A {side} {i}"
                if i in unit:  # D (covers i and i + 1)
                    th = e.phi_lo - unit_angle(unit[i], gb)
                    if (
                        th >= 0
                        and th <= E.PI
                        and rho * (span / 2).sin() <= (th + span / 2).sin()
                    ):
                        covered |= {i, i + 1}
                        continue
                    return f"lemma D {side} {i}"

        refs = set()
        if m == 0:
            # mode 0, J atom at pi/2: S = e_g - (J - K)(c, s) (mid_identities.mode0_J_suffix), J = 0, so
            # |S|^2 = 1 - K (2u - K) with 2u - K = s p: |S| <= 1 iff K >= 0 (p > 0)
            i0 = next(
                i
                for i in range(n - 1)
                if lst[i].kind == "atom" and rows[i][1] == frozenset({"J"})
            )
            if gb["p"] > 0 and (gb["K"] >= 0 or "K" in relax):
                covered.add(i0)
                refs.add(i0)
            else:
                return f"mode 0 K sign {side}"
        if "J tail" in relax:
            # suffixes from inside the band right after the lone J atom (index iJ, a unit suffix U = e_phi):
            # S(u) = V(u) - (cJ, 0), V(u) = U - (first part u of the band). |V(u)| <= 1 by the chord lemma (delete
            # case, theta = w_lo - phi); then |S|^2 = |V|^2 - 2cJ V_x + c^2 J^2 <= 1 when V_x >= cJ/2 and J >= 0
            # (J >= 0: the 1->2 switch parameter, mid_switch.py)
            iJ = next(
                i
                for i in range(n - 1)
                if lst[i].kind == "atom" and rows[i][1] == frozenset({"J"})
            )
            i0 = iJ + 1
            if iJ not in unit or lst[i0].kind != "band":
                return f"J tail structure {side}"
            ph = unit_angle(unit[iJ], gb)
            e = lst[i0]
            rho = rho_val(rows[i0][3], gb)
            span = e.phi_hi - e.phi_lo
            th = e.phi_lo - ph
            Bx = e.box()[0]
            if not (
                th >= 0
                and th <= E.PI
                and rho * (span / 2).sin() <= (th + span / 2).sin()
                and ph.cos() - Bx >= gb["c"] * gb["J"] / 2
            ):
                return f"J tail {side}"
            covered.add(i0)

        # Q: references = unit suffixes, refs, and suffixes certified < 1 (sum of whole elements)
        def S_full(i):
            return (
                sum((x.vec[0] for x in lst[i:]), arb(0)),
                sum((x.vec[1] for x in lst[i:]), arb(0)),
            )

        # quadrant: local angle in [pi/2, pi]; the lone J atom (Q normal rotated by t + pi/2, local angle -t + t +
        # pi/2) is exactly at pi/2, i.e. vector (J c, 0) with J >= 0
        def in_quad(i):
            x = lst[i]
            if x.kind == "atom" and rows[i][1] == frozenset({"J"}):
                if m in (0, 1):
                    return True  # J = 0 exactly (the mode 0 equation): the zero vector
                return bool(
                    x.phi_lo.union(x.phi_hi).contains(E.PI / 2) and gb["J"] >= 0
                ) or bool(x.phi_lo >= E.PI / 2 and x.phi_hi <= E.PI)
            return bool(x.phi_lo >= E.PI / 2 and x.phi_hi <= E.PI)

        quad = [in_quad(i) for i in range(n - 1)] + [True]
        for i in range(n - 1):
            if i in covered:
                continue
            for r in range(i):
                if not all(quad[r:]):
                    continue
                ok_r = r in unit or r in refs
                if not ok_r:
                    Sx, Sy = S_full(r)
                    ok_r = bool(Sx * Sx + Sy * Sy < 1)
                if ok_r:
                    covered.add(i)
                    break
        skip = lambda i, j_, l, has_down, cv=covered: has_down and i in cv
        ok, why, _ = E.check(
            lst, arb(1), arb(LHI), late_upto=gm["t"], skip_family=False, skip=skip
        )
        if not ok:
            if "full" in relax and why[0] == 0 and why[1] == n - 1:
                continue
            return f"strict {side} {why}"
    return "ok"


LHI = 1  # control knob: a stronger claim must fail somewhere


if __name__ == "__main__":
    import mid_cons as MC

    for m in range(8):
        lo, hi = MC.RANGES[m]
        k0 = (mpf(lo) + mpf(hi)) / 2
        print(m, mp.nstr(k0, 8), lower_box(k0, k0 + mpf("0.000005"), m))
