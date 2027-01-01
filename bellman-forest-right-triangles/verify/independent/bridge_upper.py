"""Claude: RT4 bridge.md modes 20 and 21 in original length units (own code, the system of rt3_slope_first extended).
Unknowns L, l (lambda), A, a (alpha), B, b (beta), G, g (gamma), p, n, d, y, m, and in 20 also f, J. With r = 1/k:
  b - rB = a - rcJ, p = 2s sin(t + lam), G = k(a - kp - l), l = rp + Y + sJ - g (Y = k(A - B) - (b - a)),
  L = G + p + A, Tx + rU = c, yL + rh + kU + f(cos tau - k sin tau) = 1, I + (-kH, -kD) + s n_alp - m e_alp = K,
  D = c^2[sb + nB - k(nb - sB)], H = c^2[k(sb + nB) + nb - sB], x = HG/g, I = (x, H), V = (X, h) = I + d(C, S2)
  (delta = 2t + lam), T = (Tx, U) = V + y(L, -l), K = T + f e_tau (tau = 2e - alp), E = (x + D, 0);
  in 20 also p = 2c sin(alp - e) and D/s + H/c = 1; in 21 J = f = 0. Answer E = p + cG + qJ + s(bet - alp).
Unit-norm equations for the four cosine-sine pairs. Mode 21 is rt3_slope_first's system exactly."""


import numpy as np
import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, arb_mat, ctx
from mpmath import findroot, mp, mpf

ctx.prec = 160
mp.dps = 50
kS = sp.symbols("k")
L, l, A, a, B, b, G, g, p, n, d, y, m, f, J = sp.symbols(
    "L l A a B b G g p n d y m f J"
)
UNK = {
    21: (L, l, A, a, B, b, G, g, p, n, d, y, m),
    20: (L, l, A, a, B, b, G, g, p, n, d, y, m, f, J),
}
RANGES = {20: (".5112915222", ".5113345180"), 21: (".5113345182", ".51134")}
r = 1 / kS
s = kS / sp.sqrt(1 + kS**2)
c = 1 / sp.sqrt(1 + kS**2)
q = s * c
c2, s2 = c**2 - s**2, 2 * s * c


def system(mode):
    JJ, ff = (J, f) if mode == 20 else (sp.Integer(0), sp.Integer(0))
    D = c**2 * (s * b + n * B - kS * (n * b - s * B))
    H = c**2 * (kS * (s * b + n * B) + n * b - s * B)
    x = H * G / g
    Cd, Sd = c2 * L - s2 * l, s2 * L + c2 * l  # cos, sin of delta = 2t + lambda
    X, h = x + d * Cd, H + d * Sd
    Tx, U = X + y * L, h - y * l
    # tau = 2e - alp: cos tau = cos(2e) A + sin(2e) a, sin tau = sin(2e) A - cos(2e) a; cos 2e = -c2, sin 2e = s2
    ct, st = -c2 * A + s2 * a, s2 * A + c2 * a
    Kx, Ky = Tx + ff * ct, U - ff * st  # K = T + f e_tau, e_v = (cos v, -sin v)
    Y = kS * (A - B) - (b - a)
    F = [
        L**2 + l**2 - 1,
        A**2 + a**2 - 1,
        B**2 + b**2 - 1,
        G**2 + g**2 - 1,
        b - r * B - (a - r * c * JJ),
        p - 2 * s * (s * L + c * l),
        G - kS * (a - kS * p - l),
        l - (r * p + Y + s * JJ - g),
        L - (G + p + A),
        Tx + r * U - c,
        y * L + r * h + kS * U + ff * (ct - kS * st) - 1,
        x - kS * H + s * a - m * A - Kx,
        H - kS * D + s * A + m * a - Ky,
    ]
    if mode == 20:
        # p = 2c sin(alp - e), sin(alp - e) = sin alp sin t - cos alp cos t = a s - A c
        F += [p - 2 * c * (a * s - A * c), D / s + H / c - 1]
    ex = dict(
        D=D, H=H, x=x, X=X, h=h, Tx=Tx, U=U, Kx=Kx, Ky=Ky, Y=Y, ct=ct, st=st, J=JJ, f=ff
    )
    return UNK[mode], F, ex


sq = {"sqrt": lambda v: arb(v).sqrt() if not isinstance(v, arb) else v.sqrt()}
A_ = lambda v: v if isinstance(v, arb) else arb(v)
_C = {}


def compiled(mode):
    if mode not in _C:
        Z, F, ex = system(mode)
        Jac = sp.Matrix(F).jacobian(Z)
        _C[mode] = dict(
            Z=Z,
            F=sp.lambdify((kS,) + Z, F, modules=[sq]),
            Fk=sp.lambdify((kS,) + Z, [sp.diff(f_, kS) for f_ in F], modules=[sq]),
            J=sp.lambdify((kS,) + Z, Jac.tolist(), modules=[sq]),
            Fm=sp.lambdify((kS,) + Z, F, modules="mpmath"),
            ex=ex,
        )
    return _C[mode]


_cache = {20: {}, 21: {}}


def seed21(kf):
    import rt3_slope_first as SF

    return SF.point(kf)


def point(kf, mode):
    kf = mpf(kf)
    C = compiled(mode)
    cache = _cache[mode]
    if not cache:
        if mode == 21:
            z = seed21(mpf("0.51134"))
            for kk in (mpf("0.51134"), mpf(RANGES[21][0])):
                z = list(
                    findroot(lambda *zz: C["Fm"](kk, *zz), z, tol=1e-40, maxsteps=100)
                )
                cache[kk] = z
        else:
            # from the mode 21 root at the switch-21 end, with f, J small, by Newton on the mode 20 system
            k0 = mpf(RANGES[20][1])
            z21 = point(mpf(RANGES[21][0]), 21)
            z = list(
                findroot(
                    lambda *zz: C["Fm"](k0, *zz),
                    list(z21) + [mpf("1e-3"), mpf("1e-6")],
                    tol=1e-40,
                    maxsteps=200,
                )
            )
            cache[k0] = z
    near = min(cache, key=lambda qq: abs(qq - kf))
    z = cache[near]
    nst = int(abs(kf - near) / mpf("2e-6")) + 1
    for i in range(1, nst + 1):
        kk = near + (kf - near) * i / nst
        z = list(findroot(lambda *zz: C["Fm"](kk, *zz), z, tol=1e-45, maxsteps=100))
    cache[kf] = z
    return z


def krawczyk(k0, k1, mode):
    """with the first-order predictor in k (as bridge_kraw.krawczyk)."""
    C = compiled(mode)
    N = len(C["Z"])
    km = (mpf(k0) + mpf(k1)) / 2
    kma = arb(mp.nstr(km, 48))
    kb = (
        arb(mp.nstr(km, 48), mp.nstr((mpf(k1) - mpf(k0)) / 2 * (1 + mpf("1e-20")), 10))
        if k1 != k0
        else kma
    )
    z0a = [arb(mp.nstr(v, 48)) for v in point(km, mode)]
    Jm = C["J"](kma, *z0a)
    Mf = np.linalg.inv(
        np.array([[float(A_(Jm[i][j]).mid()) for j in range(N)] for i in range(N)])
    )
    Fkm = np.array([float(A_(v).mid()) for v in C["Fk"](kma, *z0a)])
    zp = [arb(float(x_)) for x_ in -Mf @ Fkm]
    M = arb_mat([[arb(float(Mf[i, j])) for j in range(N)] for i in range(N)])
    dk = kb - kma
    cen = [z0a[i] + zp[i] * dk for i in range(N)]
    JC, FkC = C["J"](kb, *cen), C["Fk"](kb, *cen)
    Gv = [
        A_(FkC[i]) + sum((A_(JC[i][j]) * zp[j] for j in range(N)), arb(0))
        for i in range(N)
    ]
    F0 = C["F"](kma, *z0a)
    MF = M * arb_mat([[A_(F0[i]) + Gv[i] * dk] for i in range(N)])
    I_ = arb_mat([[arb(int(i == j)) for j in range(N)] for i in range(N)])
    for rr in (
        1e-30,
        1e-24,
        1e-18,
        1e-14,
        1e-12,
        1e-10,
        1e-9,
        1e-8,
        3e-8,
        1e-7,
        3e-7,
        1e-6,
        3e-6,
        1e-5,
        3e-5,
        1e-4,
    ):
        rad = arb(0, rr)
        Zb = [cen[i] + rad for i in range(N)]
        JZ = arb_mat([[A_(v) for v in row] for row in C["J"](kb, *Zb)])
        Cm = I_ - M * JZ
        Kd = [
            -MF[i, 0] + sum((Cm[i, j] * rad for j in range(N)), arb(0))
            for i in range(N)
        ]
        if all(Kd[i].abs_upper() < rr for i in range(N)):
            return kb, [cen[i] + Kd[i] for i in range(N)]
    return kb, None


def derived(kb, K, mode):
    vals = dict(zip([str(z_) for z_ in UNK[mode]], K))
    Lv, lv, Av, av, Bv, bv, Gv, gv, pv, nv_, dv, yv, mv = (
        vals[x_] for x_ in ["L", "l", "A", "a", "B", "b", "G", "g", "p", "n", "d", "y", "m"]
    )
    fv = vals.get("f", arb(0))
    Jv = vals.get("J", arb(0))
    t = kb.atan()
    s_, c_ = t.sin(), t.cos()
    r_ = 1 / kb
    lam, alp, bet, gam = (
        (lv / Lv).atan(),
        (av / Av).atan(),
        (bv / Bv).atan(),
        (gv / Gv).atan(),
    )
    Dv = c_**2 * (s_ * bv + nv_ * Bv - kb * (nv_ * bv - s_ * Bv))
    Hv = c_**2 * (kb * (s_ * bv + nv_ * Bv) + nv_ * bv - s_ * Bv)
    xv = Hv * Gv / gv
    dl = 2 * t + lam
    e = arb.pi() / 2 - t
    tau = 2 * e - alp
    Xv, hv = xv + dv * dl.cos(), Hv + dv * dl.sin()
    Txv, Uv = Xv + yv * Lv, hv - yv * lv
    Kxv, Kyv = Txv + fv * tau.cos(), Uv - fv * tau.sin()
    P = dict(
        t=t,
        s=s_,
        c=c_,
        r=r_,
        L=Lv,
        l=lv,
        A=Av,
        a=av,
        B=Bv,
        b=bv,
        G=Gv,
        g=gv,
        p=pv,
        n=nv_,
        d=dv,
        y=yv,
        m=mv,
        f=fv,
        J=Jv,
        lam=lam,
        alp=alp,
        bet=bet,
        gam=gam,
        delta=dl,
        tau=tau,
        D=Dv,
        H=Hv,
        x=xv,
        X=Xv,
        h=hv,
        Tx=Txv,
        U=Uv,
        Kx=Kxv,
        Ky=Kyv,
        e=e,
        mode=mode,
    )
    P["E"] = pv + c_ * Gv + s_ * c_ * Jv + s_ * (bet - alp)
    P["len"] = (xv**2 + Hv**2).sqrt() + dv + yv + fv + mv + s_ * (bet - alp) + nv_
    return P


if __name__ == "__main__":
    for md in (21, 20):
        for kf in (RANGES[md][0], RANGES[md][1]):
            z = point(kf, md)
            P = derived(arb(kf), [arb(mp.nstr(v, 48)) for v in z], md)
            print(
                md,
                kf,
                "E*q?",
                P["E"].str(12),
                "len-E",
                (P["len"] - P["E"]).str(3),
                "f",
                P["f"].str(5),
                "J",
                P["J"].str(5),
                "d",
                P["d"].str(5),
                "lam,t,del,tau,e,gam,alp,bet",
                [
                    round(float(P[x_].mid()), 5)
                    for x_ in ("lam", "t", "delta", "tau", "e", "gam", "alp", "bet")
                ],
                flush=True,
            )
            kb, K = krawczyk(mpf(kf), mpf(kf) + mpf("1e-6"), md)
            print("   krawczyk 1e-6", K is not None, flush=True)
