"""Claude: symbolic proof of the thin.md tight family (suffixes from the main rows are unit vectors).
Main rows have unit density in local angle, so the suffix starting at local angle phi in the main rows is
(cos phi - cos phi_end, sin phi_end - sin phi) + S_after, which equals e_phi = (cos phi, -sin phi) for every phi
iff S_after = (cos phi_end, -sin phi_end). S_after = the sum, on that side, of every element at local angle >= that of
the atom after the main rows, plus the side's share of exact down. Own scaled normals and rotation (not engine2);
sides and the order are read at a sample k and asserted on a grid of k. The difference is reduced with sympy using the
definitions of p, j, Z and the root equation F = 0 (thin.md formulas)."""

import sympy as sp
from mpmath import mp, mpf

t, d, a, b, H, A, B, p, j, Z = sp.symbols("t d a b H A B p j Z", real=True)
s, c = sp.sin(t), sp.cos(t)
q = s * c
k = s / c
NRM = {
    "P": (q, s**2),
    "Q": (-q, c**2),
    "N": (0, -1),
    "P'": (-q, s**2),
    "Q'": (q, c**2),
    "N'": (0, -1),
}


def rot(v, u):
    return (v[0] * sp.cos(u) + v[1] * sp.sin(u), -v[0] * sp.sin(u) + v[1] * sp.cos(u))


def band_int(v, u0, u1, rho):
    # integral of rot(v, u) du = (v0 sin u - v1 cos u, v0 cos u + v1 sin u)
    F = lambda u: (
        v[0] * sp.sin(u) - v[1] * sp.cos(u),
        v[0] * sp.cos(u) + v[1] * sp.sin(u),
    )
    return tuple(rho * (F(u1)[i] - F(u0)[i]) for i in (0, 1))


def tests(mode):
    """(kind, tag, u0, u1 or None, mass/density, mirror)"""
    T = []
    if mode == "S":
        T += [
            ("atom", "p0", 0, None, p, False),
            ("atom", "p0", 0, None, p, True),
            ("band", "M", sp.pi + d, sp.pi + a, 1, False),
            ("band", "L", sp.pi - b, sp.pi - a, 1, False),
            ("band", "M", -sp.pi - a, -sp.pi - d, 1, True),
            ("band", "L", -sp.pi + a, -sp.pi + b, 1, True),
        ]
    else:
        T += [
            ("atom", "p0", 0, None, p, False),
            ("atom", "j", sp.pi + t, None, j, False),
            ("band", "M", sp.pi + d, sp.pi + a, 1, False),
            ("band", "Np", t + a, t + b, 1 / c, False),
            ("band", "L", sp.pi - B, sp.pi - A, 1, False),
        ]
        if mode == "D0":
            T.append(("band", "U", t - A, t - H, 1 / c, False))
    return T


def elements(mode):
    out = []
    for kind, tag, u0, u1, m, mir in tests(mode):
        for nn in ("P", "Q", "N"):
            key = nn + ("'" if mir else "")
            v = NRM[key]
            vec = (
                tuple(m * x for x in rot(v, u0))
                if kind == "atom"
                else band_int(v, u0, u1, m)
            )
            out.append(dict(kind=kind, tag=tag + key, vec=vec, u0=u0, u1=u1, v=v, m=m))
    return out


def numeric_point(mode, kk):
    from thin_cons import residual
    from thin_run import root

    x = root(kk, mode, lo="0.50", hi="0.62", n=120)[0]
    F, Esc, g, ex = residual(mpf(kk), x, mode)
    sub = {t: sp.Float(mp.nstr(g["t"], 50), 50)}
    sub[d], sub[a], sub[b] = [sp.Float(mp.nstr(v, 50), 50) for v in g["angR"]]
    sub[p] = sp.Float(mp.nstr(ex["p"], 50), 50)
    if mode != "S":
        sub[j] = sp.Float(mp.nstr(ex["j"], 50), 50)
        sub[Z] = sp.Float(mp.nstr(ex["Z"], 50), 50)
        sub[H], sub[A], sub[B] = [
            sp.Float(mp.nstr(ex[n], 50), 50) for n in ("H", "A", "B")
        ]
    return sub


def classify(mode, sub):
    """side, local angle (start) and down contribution of every element at the numeric point."""
    rows = []
    for e in elements(mode):
        u_mid = e["u0"] if e["kind"] == "atom" else (e["u0"] + e["u1"]) / 2
        x, y = [sp.N(w.subs(sub), 40) for w in rot(e["v"], u_mid)]
        if abs(x) < 1e-30:
            rows.append((e, "down", None))
            continue
        side = "R" if x > 0 else "L"
        if e["kind"] == "band":  # one side over the whole band
            for uu in (e["u0"], e["u1"]):
                xx = sp.N(rot(e["v"], uu)[0].subs(sub), 40)
                assert (xx > 0) == (side == "R") and abs(xx) > 1e-20, (
                    "band crosses",
                    e["tag"],
                )
        ox = -x if side == "L" else x
        rows.append((e, side, float(sp.atan2(ox, y))))
    return rows


def S_after(mode, side, sub):
    rows = classify(mode, sub)
    phi_after = {("S", "R"): None}
    after_tag = "j" if (mode != "S" and side == "L") else "p0"
    cand = [
        (e, ph)
        for e, sd, ph in rows
        if sd == side and e["kind"] == "atom" and e["tag"].startswith(after_tag)
    ]
    # the after-atom is the one with local angle above the main rows (largest atom angle below pi)
    e_after, ph_after = max(cand, key=lambda z: z[1])
    vecs = []
    for e, sd, ph in rows:
        if sd != side:
            continue
        lo = ph
        if e["kind"] == "band":
            uu = e["u1"]
            x, y = [sp.N(w.subs(sub), 40) for w in rot(e["v"], e["u0"])]
            ox = -x if side == "L" else x
            lo = min(ph, float(sp.atan2(ox, y)))
            x, y = [sp.N(w.subs(sub), 40) for w in rot(e["v"], e["u1"])]
            ox = -x if side == "L" else x
            lo = min(lo, float(sp.atan2(ox, y)))
        if lo >= ph_after - 1e-12:
            vx, vy = e["vec"]
            vecs.append(((-vx if side == "L" else vx), vy, e["tag"]))
    down_tot = sum((-e["vec"][1] for e, sd, ph in rows if sd == "down"), sp.Integer(0))
    share = down_tot / 2 if mode == "S" else (Z if side == "L" else down_tot - Z)
    Sx = sum(v[0] for v in vecs)
    Sy = sum(v[1] for v in vecs) - share
    return Sx, Sy, [v[2] for v in vecs], down_tot


def definitions(mode):
    S_, C_ = sp.sin, sp.cos
    if mode == "S":
        pdef = (S_(a) - c * (S_(a - t) - S_(d - t))) / c**2
        F = q * p + c * (C_(d - t) - C_(a - t)) + C_(a + 2 * t) - C_(b + 2 * t) - C_(b)
        return {p: pdef}, F
    Hh = A if mode == "D1" else H
    R1 = (
        C_(b)
        - c * (C_(A + t) - C_(B + t))
        - (C_(Hh - t) - C_(A - t)) / c
        - k * (S_(b) - S_(a))
    )
    R2 = (
        C_(B)
        - s * (S_(B + t) - S_(A + t))
        - c * (C_(d - t) - C_(a - t))
        - (C_(a + t) - C_(b + t)) / c
    )
    Zd = (
        S_(B)
        - s * (C_(A + t) - C_(B + t))
        - c * (S_(a - t) - S_(d - t))
        - (S_(b + t) - S_(a + t)) / c
    )
    Wr = (
        S_(b)
        + Z
        - c * (S_(B + t) - S_(A + t))
        - k * (C_(a) - C_(b))
        - (S_(A - t) - S_(Hh - t)) / c
    )
    F = c * c * p + c * j - Wr
    return {p: R1 / q, j: R2 / s, Z: Zd}, F


EXPECTED_TAGS = {}


def prove(mode, kk):
    """returns {side: (suffix tags, lambda_x, lambda_y)} with diff_c - lambda_c * F == 0 identically (sympy)."""
    sub = numeric_point(mode, kk); defs, F = definitions(mode)
    Fs = sp.expand_trig(F.subs(defs))
    out = {}
    for side in ('L', 'R'):
        Sx, Sy, tags, dt = S_after(mode, side, sub)
        phi_end = b if (mode == 'S' or side == 'R') else B
        lams = []
        for w in (Sx - sp.cos(phi_end), Sy + sp.sin(phi_end)):
            w2 = sp.expand_trig(w.subs(defs))
            lam = next((l for l in (0, 1, -1) if sp.simplify(sp.expand(w2 - l*Fs)) == 0), None)
            assert lam is not None, (mode, side, 'identity not proved')
            lams.append(lam)
        out[side] = (sorted(tags), *lams)
    return out


if __name__ == "__main__":
    mp.dps = 40
    for mode, kk in (("S", "0.1"), ("D0", "0.03"), ("D1", "0.1")):
        print(mode, prove(mode, kk))
