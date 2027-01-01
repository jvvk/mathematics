"""Claude: RT4 bridge.md mode 19, [.5100242, .5112915], own sympy system for Krawczyk certification with the
direct_kraw routines (as ins_kraw for modes 12-18). Unknowns z, m, d0, cI (= cos I), ph = (d - b)/2, rho (the text's runB has u; u = tan(dl/2) here).
Conventions of ins_kraw: left local coordinates with T = (0, h), V = T + (m/s) e_A, the unit arc on the left about
Em = (-x, 0); right coordinates share T, Tr = T + rho e_B0, right endpoint E = (x, 0).
  A = e - asin z, F = e + asin z, J = 2z; (1) of middle.md with c for s on (B, b, d, I), delta = 2 atan u:
  b - B = I - d = delta, tan((d - b)/2) = c sin delta/(1 - c cos delta); G = pi - t - d, H = pi - t - b,
  C = 2e - G, p = 2 sin(G - e)/s, j = cos I/s, Z = sin I; xi = 1 on [F, B] plus 1/c on [b, d].
Equations: cos G = cJ + n_x; sin G = p + sJ + cj - Z + n_y; |top| = 1; V - Em = n_F - w e_F (two components,
w = z/(1 + sqrt(1 - z^2))); (Y - Tr).n_C = 0, with Y = E + Delta, Delta = -d0 e_G + (n_G - n_H - u e_H)/c,
(x + y) sin I = (n_B + u e_B).n_I, x - y = k/(1 + c) - Delta.n_e/c + dx + dy/k, h = (1 - s(y + dx))/c - dy.
Answer (scaled) p + j + J + (B - F) + (d - b)/c."""

import inspect
import sys

import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from mpmath import mp, mpf

import direct_kraw as DK

t, s, c, q, k = DK.t, DK.s, DK.c, DK.q, DK.k
e, Wn = sp.pi / 2 - t, sp.pi / 2 + t
nv, ev, dot, sub, add, mul = DK.nv, DK.ev, DK.dot, DK.sub, DK.add, DK.mul
z, m, d0, cI, ph, rho = sp.symbols("z m d0 cI ph rho", real=True)
UNK = {19: (z, m, d0, cI, ph, rho)}
RANGES = {19: (".5100242136", ".5112915219")}
Iv = lambda a0, a1: (sp.cos(a0) - sp.cos(a1), sp.sin(a1) - sp.sin(a0))


def system(mode=19):
    assert mode == 19
    eqs, signs, pos, zero_ok = [], [], {}, set()
    A = e - sp.asin(z)
    F = e + sp.asin(z)
    J = 2 * z
    I = sp.acos(cI)
    # unknown ph = (d - b)/2 (u is badly curved: 1 - c cos delta ~ 1 - c); (1) with c: tan ph (1 - c cos dl) =
    # c sin dl, i.e. sin(dl + ph) = sin(ph)/c, so dl = asin(sin(ph)/c) - ph, u = tan(dl/2)
    dl = sp.asin(sp.sin(ph) / c) - ph
    u = sp.tan(dl / 2)
    d = I - dl
    b = d - 2 * ph
    B = b - dl
    G, H = sp.pi - t - d, sp.pi - t - b
    C = 2 * e - G
    p = 2 * sp.sin(G - e) / s
    j = cI / s
    Zd = sp.sin(I)
    i1, i2 = Iv(F, B), Iv(b, d)
    nx, ny = i1[0] + i2[0] / c, i1[1] + i2[1] / c
    eqs.append(sp.cos(G) - c * J - nx)
    eqs.append(sp.sin(G) - (p + s * J + c * j - Zd + ny))
    top = (sp.cos(A) + q * p, c * c * p - sp.sin(A))
    eqs.append(dot(top, top) - 1)
    B0 = sp.atan(top[1] / top[0])
    dx, dy = rho * sp.cos(B0), -rho * sp.sin(B0)
    Dl = add(mul(-d0, ev(G)), mul(1 / c, sub(sub(nv(G), nv(H)), mul(u, ev(H)))))
    xpy = dot(add(nv(B), mul(u, ev(B))), nv(I)) / sp.sin(I)
    xmy = k / (1 + c) - dot(Dl, nv(e)) / c + dx + dy / k
    x, y = (xpy + xmy) / 2, (xpy - xmy) / 2
    h = (1 - s * (y + dx)) / c - dy
    T = (sp.Integer(0), h)
    Tr = (dx, h + dy)
    Em = (-x, sp.Integer(0))
    E = (x, sp.Integer(0))
    V = add(T, mul(m / s, ev(A)))
    w = z / (1 + sp.sqrt(1 - z**2))
    VE = sub(sub(V, Em), sub(nv(F), mul(w, ev(F))))
    eqs += [VE[0], VE[1]]
    Y = add(E, Dl)
    eqs.append(dot(sub(Y, Tr), nv(C)))
    K = add(Em, add(nv(B), mul(u, ev(B))))
    yE = (y, sp.Integer(0))
    Yc = sub(add(Y, mul(d0, ev(G))), mul(1 / c, nv(G)))  # centre of the right 1/c arc
    # pieces (each length >= 0)
    pos["T-V"] = m / s
    pos["V-unit"] = w
    pos["unit"] = B - F
    pos["unit-K"] = u
    pos["K-end"] = dot(sub(yE, K), ev(I))
    pos["top"] = rho
    pos["Tr-Y"] = dot(sub(Y, Tr), ev(C))
    pos["Y-end"] = d0
    pos["carc"] = H - G
    pos["carc-E"] = u / c
    # orders: 0 < B0 < t < C < e < G <= H < pi/2 ; t < A < e < F <= B <= b? (B < b by delta) ; I < pi/2
    pos["top0"] = top[0]
    pos["B0"] = B0
    pos["t-B0"] = t - B0
    pos["C-t"] = C - t
    pos["e-C"] = e - C
    pos["G-e"] = G - e
    pos["pi/2-H"] = sp.pi / 2 - H
    pos["A-t"], pos["e-A"], pos["F-e"] = A - t, e - A, F - e
    pos["I-B"] = I - B
    pos["pi/2-I"] = sp.pi / 2 - I
    pos["p"], pos["j"], pos["Z"], pos["J"] = p, j, Zd, J
    ans = p + j + J + (B - F) + (d - b) / c
    pos["dl"] = dl  # b - B = I - d >= 0 (incoming switch-19 quantity u has its sign)
    extra = dict(
        ans=ans,
        p=p,
        j=j,
        J=J,
        Z=Zd,
        A=A,
        F=F,
        I=I,
        B=B,
        b=b,
        d=d,
        G=G,
        H=H,
        C=C,
        x=x,
        y=y,
        h=h,
        nx=nx,
        ny=ny,
        d0=d0,
        u=u,
        dl=dl,
        ph=ph,
        m=m,
        z=z,
        t=t,
        s=s,
        c=c,
        q=q,
        k=k,
        rho=rho,
        B0=B0,
        w=w,
        top0=top[0],
        top1=top[1],
        Kx=K[0],
        Ky=K[1],
        Yx=Y[0],
        Yy=Y[1],
        Vx=V[0],
        Vy=V[1],
        Trx=Tr[0],
        Try=Tr[1],
        Ycx=Yc[0],
        Ycy=Yc[1],
    )
    return UNK[mode], eqs, signs, pos, zero_ok, extra


def seed18(kf):
    """the mode 18 root at kf mapped by the switch identification (u = 0, B = b = d = I, z, m, d0, rho kept)."""
    import ins_kraw as IK

    Z18 = IK.UNK[18]
    r = dict(zip(Z18, IK.point(kf, 18)))
    ex = IK.system(18)[5]
    I18 = sp.N(ex["I"].subs({**r, IK.k: kf}), 40)
    g = {str(a): v for a, v in r.items()}
    return [g["z"], g["m"], g["d0"], mpf(str(sp.cos(I18))), mpf(0), g["rho"]]  # ph = 0 at u = 0


_ROOTS = {}


def point(kf, mode=19):
    """mpmath root by continuation in k from the switch (seed18 at the bracket end), steps of 1e-5."""
    kf = mpf(kf)
    Z_, eqs, *_r = system(mode)
    F = sp.lambdify((k,) + Z_, eqs, "mpmath")
    k0 = mpf(RANGES[19][0])
    if not _ROOTS:
        x = seed18(k0)
        _ROOTS[k0] = list(
            mp.findroot(lambda *a: F(k0, *a), x, tol=mpf(10) ** -40, maxsteps=80)
        )
    kn = min(_ROOTS, key=lambda kk: abs(kk - kf))
    x = _ROOTS[kn]
    n = int(abs(kf - kn) / mpf("1e-5")) + 1
    for i in range(1, n + 1):
        kk = kn + (kf - kn) * i / n
        x = list(mp.findroot(lambda *a: F(kk, *a), x, tol=mpf(10) ** -40, maxsteps=80))
    _ROOTS[kf] = x
    return x


ARB = dict(DK.ARB, tan=lambda v: v.tan(), cot=lambda v: v.cos() / v.sin())
A_, to_arb = DK.A_, DK.to_arb


def _lam(args, exprs):
    return sp.lambdify(args, exprs, modules=[ARB])


CACHE, POSD, DERIV = {}, {}, {}
np = __import__("numpy")
arb = __import__("flint").arb
arb_mat = __import__("flint").arb_mat
for _nm in (
    "compiled",
    "krawczyk",
    "pos_derivs",
    "certify_box",
    "derived_exprs",
    "enclose",
):
    exec(inspect.getsource(getattr(DK, _nm)), globals())


_krawczyk_plain = krawczyk


def krawczyk(k0, k1, mode, z0=None):
    """Krawczyk with a first-order predictor in k: centre c(k) = z0 + zp (k - km), zp ~ dz/dk at km (any zp is
    valid). For every k in the box, K(k) - c(k) = -M F(k, c(k)) + (I - M J(k, Zb)) [-r, r], with
    F(k, c(k)) = F(km, z0) + int (F_k + J zp)(k', c(k')) dk' enclosed by (F_k + J zp)(kb, c(kb)) (kb - km); if
    |K(k) - c(k)| < r componentwise the root at k is unique in c(k) + [-r, r] (the union over k is returned)."""
    if mpf(k1) == mpf(k0):
        return _krawczyk_plain(k0, k1, mode, z0)
    from boxes import ball

    C = compiled(mode)
    N = len(C["Z"])
    km = (mpf(k0) + mpf(k1)) / 2
    kma = to_arb(km)
    kb = ball(k0, k1)
    z0 = z0 or point(km, mode)
    z0a = [to_arb(v) for v in z0]
    Jm = C["J"](kma, *z0a)
    Jf = np.array([[float(A_(Jm[i][j]).mid()) for j in range(N)] for i in range(N)])
    Mf = np.linalg.inv(Jf)
    Fkm = np.array([float(A_(v).mid()) for v in C["Fk"](kma, *z0a)])
    zp = [arb(float(x)) for x in -Mf @ Fkm]
    M = arb_mat([[arb(float(Mf[i, j])) for j in range(N)] for i in range(N)])
    dk = kb - kma
    cen = [z0a[i] + zp[i] * dk for i in range(N)]
    JC = C["J"](kb, *cen)
    FkC = C["Fk"](kb, *cen)
    G = [A_(FkC[i]) + sum((A_(JC[i][j]) * zp[j] for j in range(N)), arb(0)) for i in range(N)]
    F0 = C["F"](kma, *z0a)
    MF = M * arb_mat([[A_(F0[i]) + G[i] * dk] for i in range(N)])
    I_ = arb_mat([[arb(int(i == j)) for j in range(N)] for i in range(N)])
    for rr in (1e-30, 1e-24, 1e-18, 1e-14, 1e-12, 1e-10, 1e-9, 1e-8, 3e-8, 1e-7, 3e-7, 1e-6, 3e-6, 1e-5, 3e-5,
               1e-4, 3e-4, 1e-3):
        rad = arb(0, rr)
        Zb = [cen[i] + rad for i in range(N)]
        try:
            JZ = arb_mat([[A_(v) for v in row] for row in C["J"](kb, *Zb)])
        except Exception:
            continue
        Cm = I_ - M * JZ
        Kd = [-MF[i, 0] + sum((Cm[i, j] * rad for j in range(N)), arb(0)) for i in range(N)]
        if all(Kd[i].abs_upper() < rr for i in range(N)):
            return kb, kma, [cen[i] + Kd[i] for i in range(N)], z0a
    return kb, kma, None, z0a


if __name__ == "__main__":
    for kf in sys.argv[1:] or [RANGES[19][0], "0.5106", RANGES[19][1]]:
        x = point(kf)
        Z_, eqs, _s, pos, _z, ex = system(19)
        sb = {k: mpf(kf), **dict(zip(Z_, x))}
        ev_ = lambda w: sp.N(sp.sympify(w).subs(sb), 20)
        print(kf, [mp.nstr(v, 12) for v in x], "ans", ev_(ex["ans"]))
        print("  neg pos:", {n: ev_(v) for n, v in pos.items() if ev_(v) < 1e-12})
