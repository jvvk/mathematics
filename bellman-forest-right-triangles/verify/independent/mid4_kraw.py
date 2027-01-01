"""Claude: Krawczyk certification for RT4 middle.md modes 6..11 (own code). The sympy system is the text's, written
independently of mid4_cons.py's mpmath version (both are checked against each other at points). The Krawczyk,
certify_box and enclose routines are direct_kraw.py's, bound to this module's system (same code, new globals)."""

import inspect
import sys

import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from mpmath import mp, mpf

import direct_kraw as DK

k = DK.k
t, s, c, q = DK.t, DK.s, DK.c, DK.q
e, Wn = sp.pi / 2 - t, sp.pi / 2 + t
nv, ev, dot, sub, add, mul = DK.nv, DK.ev, DK.dot, DK.sub, DK.add, DK.mul
z, m, d0, xy, l, u, z2, J_, rho, v2 = sp.symbols("z m d0 xy l u z2 J rho v2", real=True)
u1s, ca, v0s, dd = sp.symbols("u1 ca v0 dd", real=True)

UNK = {
    6: (z, u1s, ca, v0s, d0, m, dd),
    7: (z, m, d0, xy, l),
    8: (z, m, d0, xy, u, z2, J_, l),
    9: (z, m, d0, xy, u, z2, J_),
    10: (z, m, d0, xy, u, z2, J_, rho),
    11: (z, m, d0, xy, u, z2, J_, rho, v2),
}
Phi = lambda P: (s * P[0] + c * P[1], c * P[0] - s * P[1])
Iv = lambda a0, a1, off: (
    sp.cos(a0 + off) - sp.cos(a1 + off),
    sp.sin(a1 + off) - sp.sin(a0 + off),
)


def system(mode):
    eqs, signs, pos = [], [], {}
    A = e - sp.asin(z)
    a = Wn - A
    if mode == 6:
        a = sp.acos(ca)
        A = Wn - a
        B = e - sp.asin(z)
        zz2, J = z, 2 * z
        F = e + sp.asin(zz2)
        R = e - sp.asin(v0s)
        G = 2 * e - R
        dl1 = 2 * sp.atan(u1s)
        b = a + 2 * sp.atan(s * sp.sin(dl1) / (1 - s * sp.cos(dl1)))
        C = b + dl1
        X1 = a - dl1
        D = X = X1
        H = Wn - b
        I = F
        xyv = (1 - dd * z) / c
        rr, v0, uu, u1, vv2 = sp.Integer(0), v0s, sp.Integer(0), u1s, sp.Integer(0)
        eqs += [A - B, R - C, sp.cos(G) - c * J]
        P = a0 = None
    else:
        zz2 = z if mode == 7 else z2
        J = 2 * z if mode == 7 else J_
        F = e + sp.asin(zz2)
        G = sp.acos(c * J)
        C = 2 * e - G
        v0 = sp.sin(G - e)
        if mode <= 8:
            u1 = (1 - s) * sp.tan((C - a) / 2) / (1 + s)
            dl1 = 2 * sp.atan(u1)
            X1, b = a - dl1, C - dl1
            H = Wn - b
        else:
            u1, dl1, X1, b, H = sp.Integer(0), sp.Integer(0), C, a, A
        a0 = Wn - F
        uu = sp.tan((X1 - a0) / 2) if mode == 7 else u
        dl = 2 * sp.atan(uu)
        X = a0 + dl
        P = a0 - 2 * sp.atan(s * sp.sin(dl) / (1 - s * sp.cos(dl)))
        D = P - dl
        I = Wn - P
        rr = rho if mode >= 10 else sp.Integer(0)
        vv2 = v2 if mode == 11 else uu
        xyv = xy
    p = 2 * v0 / s
    if mode >= 10:
        top = (sp.cos(A) + q * p, c * c * p - sp.sin(A))
        dx, dy = rr * top[0], -rr * top[1]  # rho e_B0, |top| = 1 imposed
    else:
        top, dx, dy = None, sp.Integer(0), sp.Integer(0)
    xmy = k / (1 + c) - d0 * v0 / c + dx + dy / k
    x, y = (xyv + xmy) / 2, (xyv - xmy) / 2
    h = (1 - s * (y + dx)) / c - dy
    T = (sp.Integer(0), h)
    Tr = (dx, h + dy)
    O = (-y, sp.Integer(0))
    By = (c * c * y, -q * y)
    D0 = c * y + s * h
    M = (-c * D0, s * D0)
    Y = sub((x, 0), mul(d0, ev(G)))
    pos["d0"] = d0
    if mode <= 8:
        U = add(T, mul(m / s, ev(H)), mul(-1 / s, nv(H)))
        pos["T-U"] = m / s
        pos["Uarc"] = A - H
    if mode == 6:
        V = sub((y, 0), mul(dd, ev(F)))
        K = sub(mul(-s, Phi(U)), By)
        eqs += [
            dot(sub(K, O), nv(D)) - 1,
            dot(sub(V, U), nv(A)) - 1 / s,
            dot(sub(Y, K), nv(C)),
        ]
        pos["U-V"] = dot(sub(V, U), ev(A))
        pos["V-end"] = dd
        K0 = BV = U2 = None
        lv = pos["U-V"]
        l2v = sp.Integer(0)
    else:
        if mode <= 8:
            V = add(U, mul(1 / s, nv(A)), mul(l, ev(A)))
            K = sub(mul(-s, Phi(U)), By)
            pos["U-V"] = l
            lv = l
        else:
            V = add(T, mul(m / s, ev(A)))
            K = add(sub(mul(-s, Phi(V)), By), nv(C))
            pos["T-V"] = m / s
            lv = sp.Integer(0)
        U2 = sub((y, 0), mul(1 / s, add(mul(vv2, ev(I)), nv(I))))
        l2v = dot(sub(U2, V), ev(F))
        K0 = sub(mul(-s, Phi(U2)), By)
        BV = sub(mul(-s, Phi(V)), By)
        eqs += [dot(sub(Y, K), nv(C)), dot(sub(V, U2), nv(F)) - 1 / s]
        pos["V-U2"] = l2v
        pos["U2arc"] = I - F
        pos["U2-end"] = vv2 / s
        if mode == 7:
            eqs += [dot(sub(K, K0), nv(X)), c * x + dot(V, nv(e)) - 1]
            pos["K0-K"] = dot(sub(K, K0), ev(X))
        else:
            three = sub(
                sub(ev(A), ev(F)),
                add(mul(J, nv(e)), mul(s, sub(ev(Wn - X1), ev(Wn - X)))),
            )
            eqs += [s * l - u1] if mode == 8 else [c * x + dot(V, nv(e)) - 1]
            eqs += [s * l2v - uu, three[0], three[1]]
            if mode == 8:
                eqs += [c * x + dot(V, nv(e)) - 1]
            if mode >= 10:
                eqs += [dot(top, top) - 1]
                pos["rho"] = rr
            if mode >= 11:
                eqs += [dot(sub(K0, Tr), nv(D))]
            pos["K0-BV"] = uu
            pos["BVarc"] = X1 - X
            if mode == 8:
                pos["BV-K"] = u1
        pos["O-K0 / u"] = uu
    # right start angle: (Tr - O).n_S = 1, (Tr - O).e_S < 0  =>  S = phi + acos(1/|Tr - O|), phi = atan(X/Y)
    TO = sub(Tr, O)
    if mode == 11:
        S = D
        pos["Tr-K0"] = dot(sub(K0, Tr), ev(D))
    else:
        S = sp.atan(TO[0] / TO[1]) + sp.acos(1 / sp.sqrt(dot(TO, TO)))
        signs.append(("TO_y", TO[1]))
        signs.append(("|TO|>1", dot(TO, TO) - 1))
        pos["Tr-O"] = dot(sub(add(O, nv(S)), Tr), ev(S))
        pos["Oarc"] = D - S
    if mode == 6:
        pos["O-K"] = dot(sub(K, add(O, nv(D))), ev(D))
    pos["K-Y"] = dot(sub(Y, K), ev(C))
    # measure, remaining equation, answer
    I12 = Iv(S, D, -t)
    Mv = [I12[0], I12[1]]
    mu = D - S
    bands = (
        [(a, b, 1 / s)]
        if mode == 6
        else [(X, X1, sp.Integer(1)), (P, a0, 1 / s), (a, b, 1 / s)]
    )
    for lo, hi, dens in bands:
        iv = Iv(lo, hi, -t)
        Mv[0] += dens * iv[0]
        Mv[1] += dens * iv[1]
        mu += dens * (hi - lo)
    j = (sp.cos(I) - c * Mv[0] - s * I12[1]) / s
    Zd = sp.sin(I) - c * Mv[1] + s * I12[0]
    eqs.insert(0, p + s * J + c * j - Zd - sp.sin(G))
    ans = p + j + J + mu
    # orders (escape section): t < S <= D <= X <= X1 <= C < e < G < pi/2, t < H <= A < e < F <= I < pi/2
    if mode <= 8:
        pos["C-X1"] = C - X1  # X1 = C from mode 9
    for nm, ex in [
        ("S-t", S - t),
        ("e-C", e - C),
        ("G-e", G - e),
        ("pi/2-G", sp.pi / 2 - G),
        ("H-t", H - t),
        ("e-A", e - A),
        ("F-e", F - e),
        ("pi/2-I", sp.pi / 2 - I),
    ]:
        pos[nm] = ex
    if mode != 6:
        pos["X-D"] = X - D
    if mode == 6:
        pos["W-D-F"] = Wn - D - F
    if mode >= 10:
        pos["top0"] = top[0]  # B0 = atan(top1/top0) in (0, t)
        pos["B0"] = sp.atan(top[1] / top[0])
        pos["t-B0"] = t - sp.atan(top[1] / top[0])
    # masses and the lower-bound side conditions (u, u1 < .1, s < .42 for convexity)
    pos["p"], pos["j"], pos["Z"] = p, j, Zd
    pos["J"] = J
    pos[".1-u"] = sp.Rational(1, 10) - uu
    pos[".1-u1"] = sp.Rational(1, 10) - u1
    pos[".42-s"] = sp.Rational(42, 100) - s
    zero_ok = set()
    extra = dict(
        ans=ans,
        p=p,
        j=j,
        J=J,
        Z=Zd,
        a=a,
        b=b,
        C=C,
        G=G,
        A=A,
        H=H,
        D=D,
        S=S,
        X=X,
        X1=X1,
        F=F,
        I=I,
        x=x,
        y=y,
        h=h,
        mu=mu,
        d0=d0,
        u=uu,
        u1=u1,
        v2=vv2,
        m=m,
        z=z,
        t=t,
        s=s,
        c=c,
        q=q,
        k=k,
        l=lv,
        l2=l2v,
        rho=rr,
        v0=v0,
        Kx=K[0],
        Ky=K[1],
        Yx=Y[0],
        Yy=Y[1],
        Vx=V[0],
        Vy=V[1],
        Mx=M[0],
        My=M[1],
    )
    if mode <= 8:
        extra.update(Ux=U[0], Uy=U[1])
    if mode != 6:
        extra.update(
            P=P, a0=a0, K0x=K0[0], K0y=K0[1], BVx=BV[0], BVy=BV[1], U2x=U2[0], U2y=U2[1]
        )
    else:
        extra.update(dd=dd)
    if mode >= 10:
        extra.update(Trx=Tr[0], Try=Tr[1], B0=sp.atan(top[1] / top[0]), top0=top[0], top1=top[1])
    return UNK[mode], eqs, signs, pos, zero_ok, extra


def point(kf, mode):
    """mpmath root ordered as UNK[mode], from mid4_cons (own code)."""
    import mid4_cons as MC

    S, sol = MC.solve(mp.nstr(kf, 30), mode)
    return list(sol)


# the direct_kraw routines, bound to this module's system / point / caches
ARB = dict(DK.ARB, tan=lambda v: v.tan(), cot=lambda v: v.cos() / v.sin())  # middle.md uses tan (relation (1) solved for u); cot from sympy derivatives of tan, as cos/sin (finite at pi/2)
A_, to_arb = DK.A_, DK.to_arb


def _lam(args, exprs):
    return sp.lambdify(args, exprs, modules=[ARB])
CACHE, POSD, DERIV = {}, {}, {}
np = __import__("numpy")  # names the bound routines use (kept explicit: a formatter drops "unused" imports)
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
    import mid4_cons as MC

    for md in range(6, 12) if len(sys.argv) < 2 else [int(x) for x in sys.argv[1:]]:
        lo, hi = map(mpf, MC.RANGES[md])
        km = (lo + hi) / 2
        # sympy system vs mpmath at the point
        S, sol = MC.solve(mp.nstr(km, 30), md)
        C = compiled(md)
        Fv = C["F"](to_arb(km), *[to_arb(v) for v in sol])
        ex = C["extra"]["ans"](to_arb(km), *[to_arb(v) for v in sol])
        w = min(mpf("0.0001"), (hi - lo) / 4)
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
