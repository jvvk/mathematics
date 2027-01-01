"""Claude: the D0/D1 switch k_f of thin.md on the window W = [.0558097, .0558097024] (contains Codex's bracket).
1. D0: A - H > 0 at W_lo, < 0 at W_hi, d(A - H)/dk < 0 on W  => unique k_f in W; A >= H on [W_lo, k_f].
2. D1: delta(A) = (L - U).n_A + 1 - 1/c < 0 at W_lo, > 0 at W_hi, d delta/dk > 0 on W => unique zero k_1;
   delta >= 0 on [k_1, W_hi] (the D1 left half dominates U at A).
3. Coincidence: with H = A the D0 equations imply the D1 left tangency (T.n_A = U.n_A + 1/c = L.n_A + 1), the other
   equations are shared, so at k_f the D0 root solves D1. The D0 enclosure on W lies inside the D1 Krawczyk
   uniqueness ball on W, hence the roots agree at k_f and delta(k_f) = the D0 switch residual = 0: k_1 = k_f.
4. Lower bound and escape on W for both modes, with only the branch conditions settled by 1-3 relaxed
   (D0: U-arc span A >= H; D1: delta(A) > 0)."""

import json

import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, arb_mat
from mpmath import mp, mpf

import thin_escape as X
import thin_kraw as TK
import thin_lower as T

mp.dps = 45
W_LO, W_HI = mpf("0.0558097"), mpf("0.0558097024")


def dZ(k0, k1, mode):
    C = TK.compiled(mode)
    N = len(C["Z"])
    kb, kma, K, z0 = TK.krawczyk(k0, k1, mode)
    JZ = arb_mat([[TK.A_(v) for v in row] for row in C["J"](kb, *K)])
    Fk = arb_mat([[-TK.A_(v)] for v in C["Fk"](kb, *K)])
    sol = JZ.solve(Fk)
    return kb, K, [sol[i, 0] for i in range(N)]


def point(kf, mode):
    kb, kma, K, z0 = TK.krawczyk(kf, kf, mode)
    return dict(zip([str(z) for z in TK.compiled(mode)["Z"]], K)), kb


def delta_A(g, kb):
    """D1 left: (L - U).n_A + 1 - 1/c, from the D1 unknowns."""
    k = kb
    t = k.atan()
    s, c = t.sin(), t.cos()
    q = s * c
    x = g["x"]
    y = x - k / (1 + c)
    h = (1 - q * x) / c**2
    U = (-x - k * h, k * x)
    L = (s * s * y - c * c * x, -q * (x + y))
    A = g["A"]
    return (L[0] - U[0]) * A.sin() + (L[1] - U[1]) * A.cos() + 1 - 1 / c


KD = mpf("0.0559")


def ddelta_pos(k0, k1):
    """d delta / dk > 0 on [k0, k1] for D1: sympy partials and the implicit dZ/dk."""
    import sympy as sp

    Zs = TK.compiled("D1")["Z"]
    k, x, A, c, s, q = TK.k, TK.x, TK.A, TK.c, TK.s, TK.q
    y = x - k / (1 + c)
    h = (1 - q * x) / c**2
    dl = (
        (s * s * y - c * c * x + x + k * h) * sp.sin(A)
        + (-q * (x + y) - k * x) * sp.cos(A)
        + 1
        - 1 / c
    )
    args = (k,) + Zs
    fk = sp.lambdify(args, sp.diff(dl, k), modules=[TK.ARB])
    fz = [sp.lambdify(args, sp.diff(dl, z), modules=[TK.ARB]) for z in Zs]
    kb1, K1, dz1 = dZ(k0, k1, "D1")
    tot = TK.A_(fk(kb1, *K1)) + sum(
        (TK.A_(fz[i](kb1, *K1)) * dz1[i] for i in range(len(Zs))), arb(0)
    )
    return bool(tot > 0)


def run():
    out = {}
    # 1. D0
    lo, klo = point(W_LO, "D0")
    hi, khi = point(W_HI, "D0")
    out["D0 A-H > 0 at lo"] = bool(lo["A"] - lo["H"] > 0)
    out["D0 A-H < 0 at hi"] = bool(hi["A"] - hi["H"] < 0)
    kb, K, dz = dZ(W_LO, W_HI, "D0")
    names = [str(z) for z in TK.compiled("D0")["Z"]]
    out["D0 (A-H)' < 0 on W"] = bool(dz[names.index("A")] - dz[names.index("H")] < 0)
    # 2. D1: delta and its total derivative (numerical-free: symbolic derivative via sympy lambdify)
    lo1, klo1 = point(W_LO, "D1")
    hi1, khi1 = point(W_HI, "D1")
    out["D1 delta(A) < 0 at lo"] = bool(delta_A(lo1, klo1) < 0)
    out["D1 delta(A) > 0 at hi"] = bool(delta_A(hi1, khi1) > 0)
    out["D1 delta' > 0 on W"] = ddelta_pos(W_LO, W_HI)
    # beyond W: delta(W_hi) > 0 and delta' > 0 on [W_hi, KD] give delta > 0 there (thin_lower_sweep relaxes the
    # box test 'D1 left delta(A) > 0' on [W_hi, KD], where delta ~ 0 is below box resolution)
    ks = [W_HI + (KD - W_HI) * i / 64 for i in range(65)]
    out["D1 delta' > 0 on [W_hi, KD]"] = all(ddelta_pos(a_, b_) for a_, b_ in zip(ks, ks[1:]))
    # 3. coincidence: D0 enclosure (x, d, a, b, A, B) inside the D1 uniqueness ball on W
    C1 = TK.compiled("D1")
    N1 = len(C1["Z"])
    kbx, kmx, K1b, z01 = TK.krawczyk(W_LO, W_HI, "D1")
    rr = max(float((K1b[i] - z01[i]).abs_upper()) for i in range(N1))
    # the Krawczyk ball that certified: smallest ladder radius exceeding the contraction
    ladder = [1e-14, 1e-12, 1e-10, 1e-8, 1e-7, 1e-6, 3e-6, 1e-5, 3e-5, 1e-4, 3e-4, 1e-3]
    R = next(r for r in ladder if r > rr)
    d0 = dict(zip(names, K))
    d1n = [str(z) for z in C1["Z"]]
    inside = all(bool(((d0[nm] - z01[i]).abs_upper()) < R) for i, nm in enumerate(d1n))
    out["D0 enclosure inside D1 uniqueness ball"] = inside
    # 4. window boxes: lower and escape, both modes, branch conditions relaxed
    T.WINDOW = True
    n = 16
    ks = [W_LO + (W_HI - W_LO) * i / n for i in range(n + 1)]
    res = {"D0": [], "D1": []}
    for mode in ("D0", "D1"):
        for a_, b_ in zip(ks, ks[1:]):
            enc = TK.enclose(a_, b_, mode)
            r = "enclosure" if enc is None else T.lower_box(a_, b_, mode, enc=enc)
            if r == "ok":
                X.RELAX = {"span U", "D1 delta(A)"}
                r = X.escape(enc[1], mode, gpoint=enc[0])
                X.RELAX = set()
            if r == "ok" and not (enc[1]["Esc"] < 2.3):
                r = "Esc >= 2.3"
            res[mode].append(r)
    T.WINDOW = False
    out["window D0 lower+escape"] = all(r == "ok" for r in res["D0"])
    out["window D1 lower+escape"] = all(r == "ok" for r in res["D1"])
    out["window results"] = res
    return out


if __name__ == "__main__":
    o = run()
    json.dump(
        {kk: (v if not isinstance(v, dict) else v) for kk, v in o.items()},
        open("thin_switch.json", "w"),
        indent=1,
        default=str,
    )
    for kk, v in o.items():
        print(kk, v if kk != "window results" else {m: set(r) for m, r in v.items()})
