"""Claude: RT4 insert.md modes 12-18, the system of ins_cons.py in sympy (own code) for Krawczyk certification with
the direct_kraw routines. Unknowns as ins_cons.NAMES; in modes 17, 18 G is an extra unknown (Z2 = C = 2e - G makes
cos G = cJ + n_x implicit). pos: every piece length (zero_ok: the pieces the text makes zero identically), the angle
orders of the escape section, the masses, top0 > 0 (B0 = atan(top1/top0))."""

import inspect
import sys

import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from mpmath import mp, mpf

import direct_kraw as DK

t, s, c, q, k = DK.t, DK.s, DK.c, DK.q, DK.k
e, Wn = sp.pi / 2 - t, sp.pi / 2 + t
nv, ev, dot, sub, add, mul = DK.nv, DK.ev, DK.dot, DK.sub, DK.add, DK.mul
z, m, d0, xy, u, z2, J, rho, v2 = sp.symbols("z m d0 xy u z2 J rho v2", real=True)
cD, cP, cM, sH, Gs = sp.symbols("cD cP cM sH G", real=True)
BASE = (z, m, d0, xy, u, z2, J, rho, v2, cD, cP, cM, sH)
UNK = {md: BASE for md in range(12, 17)}
UNK.update({17: BASE + (Gs,), 18: BASE + (Gs,)})
Phi = lambda P_: (s * P_[0] + c * P_[1], c * P_[0] - s * P_[1])
Iv = lambda a0, a1, off: (
    sp.cos(a0 + off) - sp.cos(a1 + off),
    sp.sin(a1 + off) - sp.sin(a0 + off),
)


def system(mode, ov=None):
    """ov: optional overrides of named derived quantities (D, P, X, dx, dy, U23 (mode 12), Z1, Z2, K0, K1, b1, b2), used only by ins_ident to
    compare two modes' systems structurally; every certification calls system(mode)."""
    ov = ov or {}
    dl = lambda w: 2 * sp.atan(w)
    ap = lambda w: 2 * sp.atan(s * sp.sin(dl(w)) / (1 - s * sp.cos(dl(w))))
    eqs, signs, pos = [], [], {}
    zero_ok = set()
    D, P, Mid, Hh = sp.acos(cD), sp.acos(cP), sp.acos(cM), sp.asin(sH)
    D, P = ov.get("D", D), ov.get("P", P)
    r1, r2 = Mid - Hh, Mid + Hh
    L, R = Wn - r2, Wn - r1
    I = Wn - P
    A = e - sp.asin(z)
    F = e + sp.asin(z2)
    a0 = Wn - F
    X = ov.get("X", a0 + dl(u))
    zb, xb = 14 <= mode <= 17, mode <= 15
    u0 = None
    if mode == 12:
        Z1 = Z2 = None
    elif mode <= 14:
        u0 = sp.tan((P - D) / 2)
        Z1 = L + dl(u0)
    else:
        Z1 = D
    Z1 = ov.get("Z1", Z1)

    def xi_of(Z2_):
        xis = [(r1, r2, sp.Integer(1))]
        if zb:
            xis.append((Wn - Z2_, Wn - Z1, -s))
        nx_, ny_, m_ = sp.Integer(0), sp.Integer(0), sp.Integer(0)
        for lo, hi, dens in xis:
            iv = Iv(lo, hi, 0)
            nx_, ny_, m_ = nx_ + dens * iv[0], ny_ + dens * iv[1], m_ + dens * (hi - lo)
        return nx_, ny_, m_

    if mode >= 17:
        G = Gs
        Z2 = ov.get("Z2", 2 * e - G)
        nx, ny, xi = xi_of(Z2)
        eqs.append(sp.cos(G) - c * J - nx)
    else:
        if mode == 13:
            Z2 = Z1
        elif mode >= 14:
            Z2 = R - dl(u)
        Z2 = ov.get("Z2", Z2)
        nx, ny, xi = xi_of(Z2)
        G = sp.acos(c * J + nx)
    C = 2 * e - G
    v0 = sp.sin(G - e)
    p = 2 * v0 / s
    top = (sp.cos(A) + q * p, c * c * p - sp.sin(A))
    B0 = sp.atan(top[1] / top[0])
    dx, dy = ov.get("dx", rho * sp.cos(B0)), ov.get("dy", -rho * sp.sin(B0))
    xmy = k / (1 + c) - d0 * v0 / c + dx + dy / k
    x, y = (xy + xmy) / 2, (xy - xmy) / 2
    h = (1 - s * (y + dx)) / c - dy
    T = (sp.Integer(0), h)
    Tr = (dx, h + dy)
    Em = (-x, sp.Integer(0))
    yE = (y, sp.Integer(0))
    By = (c * c * y, -q * y)
    Bc = lambda U: sub(mul(-s, Phi(U)), By)
    Bs = Bc(Em)
    Y = sub((x, sp.Integer(0)), mul(d0, ev(G)))
    V = add(T, mul(m / s, ev(A)))
    BV = Bc(V)
    K = add(BV, nv(C))
    U2 = U3 = K0 = K1 = b1 = b2 = None
    if mode == 12:
        rU = (1 / s - 1) / sp.cos(Hh)
        U2 = U3 = ov.get("U23", sub(Em, mul(rU, nv(Mid))))
        K0 = K1 = Bc(U2)
        b1 = b2 = (1 / s - 1) * sp.tan(Hh)
    else:
        if mode <= 14:
            U2 = sub(yE, mul(1 / s, add(mul(v2, ev(I)), nv(I))))
            b2 = dot(sub(U2, Em), ev(r2))
            K0 = Bc(U2)
        else:
            K0 = add(Bs, mul(1 - s, nv(D)))
        if mode <= 16:
            U3 = add(
                sub(V, mul(1 / s, nv(F))), mul((v2 if mode == 16 else u) / s, ev(F))
            )
            b1 = -dot(sub(U3, Em), ev(r1))
            K1 = Bc(U3)
        else:
            K1 = add(Bs, mul(1 - s, nv(C)))
    K0, K1 = ov.get("K0", K0), ov.get("K1", K1)
    b1, b2 = ov.get("b1", b1), ov.get("b2", b2)
    bands = [(P, L, 1 / s), (R, a0, 1 / s)]
    if zb:
        bands.append((Z1, Z2, sp.Integer(1)))
    if xb:
        bands.append((X, C, sp.Integer(1)))
    M1, M2, mu = sp.Integer(0), sp.Integer(0), sp.Integer(0)
    for lo, hi, dens in bands:
        iv = Iv(lo, hi, -t)
        M1, M2, mu = M1 + dens * iv[0], M2 + dens * iv[1], mu + dens * (hi - lo)
    j = (sp.cos(I) - c * M1) / s
    Zd = sp.sin(I) - c * M2
    eqs.insert(0, p + s * J + c * j - Zd + ny - sp.sin(G))
    if mode <= 15:
        three = sub(
            sub(ev(A), ev(F)), add(mul(J, nv(e)), mul(s, sub(ev(Wn - C), ev(Wn - X))))
        )
        eqs += [three[0], three[1]]
    else:
        eqs += [z - z2, J - 2 * z]
    eqs.append(dot(top, top) - 1)
    eqs.append(c * x + dot(V, nv(e)) - 1)
    if mode == 12:
        eqs.append(dot(sub(V, U3), nv(F)) - 1 / s)
        eqs.append(dot(sub(U3, V), ev(F)) - u / s)
        eqs.append(dot(sub(yE, U2), nv(I)) - 1 / s)
        eqs.append(dot(sub(yE, U2), ev(I)) - v2 / s)
        eqs.append(dot(sub(K0, Tr), nv(D)))
        eqs.append(dot(sub(Y, K), nv(C)))
        chord = sub(
            sub(ev(D), ev(X)), mul(1 / s, add(sub(ev(P), ev(L)), sub(ev(R), ev(a0))))
        )
        eqs += [chord[0], chord[1]]
    else:
        eqs.append(dot(sub(K0, Tr), nv(D)) if mode <= 17 else dot(sub(Y, Tr), nv(C)))
        eqs.append(
            dot(sub(Y, K), nv(C))
            if mode <= 15
            else (dot(sub(Y, K1), nv(C)) if mode <= 17 else D - C)
        )
        eqs.append(dot(sub(U2, Em), nv(r2)) - (1 - 1 / s) if mode <= 14 else r2 - I)
        eqs.append(dot(sub(U3, Em), nv(r1)) - (1 - 1 / s) if mode <= 16 else r1 - F)
        if mode >= 15:
            eqs.append((x + y) * sp.sin(I) - 1)
        if mode == 13:
            eqs.append(dot(sub(K1, K0), nv(Z1)))
            eqs.append((R - Z1) - dl(u))
        if mode <= 14:
            eqs.append((L - P) - ap(u0))
        if mode == 14:
            eqs.append(s * b2 - (1 - s) * u0)
        if 14 <= mode <= 16:
            eqs.append(s * b1 - (1 - s) * u)
        if mode <= 16:
            eqs.append((a0 - R) - ap(u))
        if mode == 15:
            eqs.append(v2 - s * (x + y) * sp.cos(I))
        if mode == 16:
            eqs.append(X - C)
        if mode >= 17:
            eqs.append(dot(sub(V, Em), nv(F)) - 1)
            eqs.append(v2 - s * dot(sub(Em, V), ev(F)))
            eqs.append(u - sp.tan((R - C) / 2))
    # pieces (ins_cons.build), each length >= 0
    pos["T-V"] = m / s
    if mode <= 16:
        pos["V-U3"] = (v2 if mode == 16 else u) / s
        pos["U3arc"] = r1 - F
        pos["b1"] = b1
    else:
        pos["V-unit"] = v2 / s
    pos["unit"] = r2 - r1
    if mode <= 14:
        pos["b2"] = b2
        pos["U2arc"] = I - r2
        pos["U2-end"] = v2 / s
    else:
        pos["unit-end"] = dot(sub(yE, add(Em, nv(I))), ev(I))
    pos["top"] = rho
    if mode == 18:
        pos["Tr-Y"] = dot(sub(Y, Tr), ev(C))
    else:
        pos["Tr-K0"] = dot(sub(K0, Tr), ev(D))
        if mode == 13:
            pos["K0-K1"] = dot(sub(K1, K0), ev(Z1))
        elif mode >= 14:
            if mode == 14:
                pos["K0-B*"] = dot(sub(add(Bs, mul(1 - s, nv(Z1))), K0), ev(Z1))
            pos["B*arc"] = Z2 - Z1
            if mode <= 16:
                pos["B*-K1"] = dot(sub(K1, add(Bs, mul(1 - s, nv(Z2)))), ev(Z2))
        if mode <= 15:
            pos["K1-BV"] = dot(sub(add(BV, nv(X)), K1), ev(X))
            pos["BVarc"] = C - X
            pos["K-Y"] = dot(sub(Y, K), ev(C))
        else:
            pos["K1-Y"] = dot(sub(Y, K1), ev(C))
    pos["Y-end"] = d0
    # orders: 0 < B0 < t; t < D <= Z1 <= Z2 <= X <= C < e; t < A < e; e < F <= r1 <= r2 <= I < pi/2; e < G < pi/2
    pos["top0"] = top[0]
    pos["B0"] = B0
    pos["t-B0"] = t - B0
    pos["D-t"] = D - t
    rt = [("D", D)]
    if mode >= 13 and mode <= 14:
        rt.append(("Z1", Z1))
    if mode >= 14 and mode <= 16:
        rt.append(("Z2", Z2))
    if mode <= 15:
        rt.append(("X", X))
    rt.append(("C", C))
    for (n0, a_), (n1, b_) in zip(rt, rt[1:]):
        if mode == 18 and (n0, n1) == ("D", "C"):
            continue  # D = C is an equation of mode 18
        pos[f"{n1}-{n0}"] = b_ - a_
    pos["e-C"] = e - C
    pos["A-t"], pos["e-A"] = A - t, e - A
    pos["F-e"], pos["pi/2-I"] = F - e, sp.pi / 2 - I
    pos["G-e"], pos["pi/2-G"] = G - e, sp.pi / 2 - G
    if mode <= 14:
        pos["L-P"] = L - P
    pos["a0-R"] = a0 - R if mode <= 16 else None
    if pos["a0-R"] is None:
        del pos["a0-R"]
    # masses
    pos["p"], pos["j"], pos["Z"], pos["J"] = p, j, Zd, J
    ans = p + j + J + mu + xi
    extra = dict(
        ans=ans,
        p=p,
        j=j,
        J=J,
        Z=Zd,
        A=A,
        F=F,
        I=I,
        P=P,
        D=D,
        C=C,
        G=G,
        X=X,
        L=L,
        R=R,
        a0=a0,
        r1=r1,
        r2=r2,
        x=x,
        y=y,
        h=h,
        mu=mu,
        xi=xi,
        nx=nx,
        ny=ny,
        d0=d0,
        u=u,
        v2=v2,
        m=m,
        z=z,
        t=t,
        s=s,
        c=c,
        q=q,
        k=k,
        rho=rho,
        v0=v0,
        B0=B0,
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
        BVx=BV[0],
        BVy=BV[1],
        Bsx=Bs[0],
        Bsy=Bs[1],
        K0x=K0[0],
        K0y=K0[1],
        K1x=K1[0],
        K1y=K1[1],
    )
    if Z1 is not None:
        extra.update(Z1=Z1, Z2=Z2)
    if u0 is not None:
        extra.update(u0=u0)
    if U2 is not None:
        extra.update(U2x=U2[0], U2y=U2[1], b2=b2)
    if U3 is not None:
        extra.update(U3x=U3[0], U3y=U3[1], b1=b1)
    return UNK[mode], eqs, signs, pos, zero_ok, extra


def point(kf, mode):
    """mpmath root ordered as UNK[mode], from ins_cons (own code), by continuation along the switch chain."""
    import ins_cons as IC

    S, sol = IC.solve_mode(mpf(mp.nstr(kf, 30)), mode)
    out = list(sol)
    if mode >= 17:
        out.append(S["G"])
    return out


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


if __name__ == "__main__":
    import ins_cons as IC

    for md in range(12, 19) if len(sys.argv) < 2 else [int(x) for x in sys.argv[1:]]:
        lo, hi = map(mpf, IC.RANGES[md])
        km = (lo + hi) / 2
        S, sol = IC.solve_mode(km, md)
        vals = list(sol) + ([S["G"]] if md >= 17 else [])
        C = compiled(md)
        Fv = C["F"](to_arb(km), *[to_arb(v) for v in vals])
        ex = C["extra"]["ans"](to_arb(km), *[to_arb(v) for v in vals])
        w = min(mpf("1e-5"), (hi - lo) / 4)
        st, out = certify_box(km - w / 2, km + w / 2, md)
        print(
            md,
            mp.nstr(km, 8),
            "F",
            max(A_(v).abs_upper() for v in Fv),
            "ans-diff",
            (A_(ex) - to_arb(S["ans"])).str(3),
            st,
            out[2]["ans"].str(10) if out else "",
            flush=True,
        )
