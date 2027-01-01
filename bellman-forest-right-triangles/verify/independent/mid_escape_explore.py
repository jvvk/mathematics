"""Claude: exploration only (mpmath, not a certificate): normal diagram of the middle.md hulls and the pieces of
G(u) = s h(pi/2 - t + u) + c h(u - t) + h(pi + u), with min(G - 1) per piece."""

from mpmath import cos, mp, mpf, pi, sin

import mid_cons as MC

mp.dps = 30


def diagram(k, m):
    v = MC.solve(k, m)
    B = MC.build(k, v, m)
    G = B["G"]
    fl = lambda P: (-P[0], P[1])
    if m <= 4:
        d, a, b, g = B["d"], B["a"], B["b"], G["g"]
        T, F, E = G["T"], G["F"], G["E"]
        R = [(-d, d, ("pt", "T", T)), (d, a, ("arc", "M", G["M"], mpf(1)))]
        if m <= 2:
            R.append((a, b, ("arc", "L", G["L"], mpf(1))))
        if m == 0:
            R.append((b, pi, ("pt", "E", E)))
        else:
            R += [(b, g, ("pt", "F", F)), (g, pi, ("pt", "E", E))]
    else:
        G = B["G"]
        c = G["c"]
        E = (G["x"], mpf(0))
        F = (G["X"], G["H"])
        Cq = (-G["X"] - G["k"] * G["H"], G["H"] - G["k"] * G["D"])
        d = G["d"] if m != 5 else G["d"]
        if m == 5:
            R = [
                (-d, d, ("pt", "T", G["T"])),
                (d, G["j"], ("arc", "M", G["M"], mpf(1))),
                (G["j"], G["a"], ("pt", "F", F)),
            ]
        else:
            Zr = (G["z"], G["h"])
            R = (
                [(-d, d, ("pt", "T", Zr))]
                if m == 6
                else [(-d, 0, ("pt", "Zl", fl(Zr))), (0, d, ("pt", "Zr", Zr))]
            )
            R.append((d, G["a"], ("pt", "F", F)))
        R += [(G["a"], G["b"], ("arc", "A", Cq, 1 / c)), (G["b"], pi, ("pt", "E", E))]
    full = list(R)
    for lo, hi, el in R:
        if el[1] in ("T", "Zl", "Zr"):
            continue
        if el[0] == "pt":
            full.append((-hi, -lo, ("pt", el[1] + "'", fl(el[2]))))
        else:
            full.append((-hi, -lo, ("arc", el[1] + "'", fl(el[2]), el[3])))
    full.sort(key=lambda z: z[0])
    return full, B


def support(full, th):
    th = (th + pi) % (2 * pi) - pi
    for lo, hi, el in full:
        if lo - mpf(10) ** -20 <= th <= hi + mpf(10) ** -20:
            n = (sin(th), cos(th))
            if el[0] == "pt":
                return el[1], el[2][0] * n[0] + el[2][1] * n[1]
            return el[1], el[2][0] * n[0] + el[2][1] * n[1] + el[3]
    raise ValueError(th)


def pieces(k, m, N=4000):
    full, B = diagram(k, m)
    t = mp.atan(k)
    s, c = sin(t), cos(t)
    al = [(pi / 2 - t, s), (-t, c), (pi, mpf(1))]
    # breakpoints in u
    bps = sorted(
        {float((lo - a0) % (2 * pi)) for lo, hi, el in full for a0, _ in al}
        | {0.0, float(2 * pi)}
    )
    out = []
    for u0, u1 in zip(bps, bps[1:]):
        if u1 - u0 < 1e-12:
            continue
        um = mpf(u0 + u1) / 2
        els = [support(full, a0 + um)[0] for a0, _ in al]
        vals = []
        for i in range(41):
            u = mpf(u0) + (mpf(u1) - mpf(u0)) * i / 40
            vals.append(sum(w * support(full, a0 + u)[1] for a0, w in al) - 1)
        out.append((u0, u1, els, float(min(vals)), float(max(vals))))
    return out, full


if __name__ == "__main__":
    import sys

    for m in [int(z) for z in sys.argv[1:]] or range(8):
        lo, hi = MC.RANGES[m]
        k = (mpf(lo) + mpf(hi)) / 2
        out, full = pieces(k, m)
        print(
            "mode",
            m,
            "k",
            mp.nstr(k, 8),
            "diagram",
            [(round(float(a), 4), round(float(b), 4), e[1]) for a, b, e in full],
        )
        for u0, u1, els, mn, mx in out:
            print(
                "   %.5f %.5f %-14s min %+.2e max %+.2e"
                % (u0, u1, ",".join(els), mn, mx)
            )
