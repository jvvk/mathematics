"""Claude: Krawczyk enclosures of the middle.md constructions (modes 0-7) on k-boxes, own sympy system from the
geometry of mid_cons. Unknowns are the tangency / switch angles plus the text's free parameters; equations are the
support equalities (tangency, switch) plus the text's defining equations. Modes 0-4 use b directly:
u = cos(b + t), w = sin(b + t), g = pi - 2t - b (m != 4). Branch signs (tangent derivative signs) are certified on the
enclosure. Derived quantities (p, J, Esc, points) by the mean-value form in k, intersected with the direct form."""

import numpy as np
import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, arb_mat, ctx
from mpmath import mp, mpf

import mid_cons as MC
from thin_kraw import A_, ARB, to_arb

ARB = dict(ARB, asin=lambda v: v.asin(), acos=lambda v: v.acos())
ctx.prec = 160
mp.dps = 45
k = sp.symbols("k", positive=True)
b, n, g, d, a, j = sp.symbols("b n g d a j")
t = sp.atan(k)
s = k / sp.sqrt(1 + k**2)
c = 1 / sp.sqrt(1 + k**2)
q = s * c
S_, C_ = sp.sin, sp.cos
nv = lambda v: (S_(v), C_(v))
ev = lambda v: (C_(v), -S_(v))
dot = lambda u, v: u[0] * v[0] + u[1] * v[1]
sub = lambda u, v: (u[0] - v[0], u[1] - v[1])


def _lam(args, exprs):
    return sp.lambdify(args, exprs, modules=[ARB])


def system(m):
    eqs, signs, ex = [], [], {}

    def tangent(P, C, r, v, sg):
        eqs.append(dot(sub(P, C), nv(v)) - r)
        signs.append((sg, dot(sub(P, C), ev(v))))

    if m <= 4:
        u, w = C_(b + t), S_(b + t)
        e = sp.pi / 2 - t
        gg = g if m == 4 else sp.pi - 2 * t - b
        if m == 0:
            nn, x = sp.Integer(0), 1 / (2 * c * w)
        elif m == 1:
            nn, x = n, (1 - 2 * n * u * w) / (2 * c * w)
        elif m == 2:
            nn = u / (w * (1 + w))
            x = (1 - nn * u) / (2 * c)
        else:
            nn, x = n, (1 + n * C_(gg + t)) / (2 * c)
        Ept = (x, 0)
        X, H = x - nn * C_(gg), nn * S_(gg)
        h = (1 - s * (c * X + s * H)) / c**2
        T = (0, h)
        if m == 4:
            Dd = c * x + s * H
            M = (-c * Dd - s * s * X, s * Dd - q * X)
        else:
            Dd = c * x + s * h
            M = (-c * Dd, s * Dd)
        L = (s * s * x - c * c * x, -2 * q * x)
        tangent(T, M, 1, d, -1)
        if m <= 2:
            eqs.append(dot(sub(L, M), nv(a)))
            signs.append((1, dot(sub(L, M), ev(a))))
            aa = a
        else:
            aa = b
        Cl = L if m <= 2 else M
        io = 1 if m == 4 else 0
        U = C_(d - t) - C_(aa - t)
        V = S_(aa - t) - S_(d - t)
        Y = c * U + C_(aa + 2 * t) - C_(b + 2 * t)
        p = (S_(aa) - c * V + io * s * U) / c**2
        J = (C_(b) - q * p - Y - io * s * V) / (2 * c)
        K = 2 * u - s * p
        one = dot(sub((X, H), Cl), nv(b)) - 1
        if m == 0:
            eqs.append(J)
        if m == 1:
            eqs += [J, J - K]
        if m == 2:
            eqs.append(J - K)
        if m == 3:
            eqs += [J - K, one]
        if m == 4:
            eqs += [one, C_(gg) - c * J - c * U, S_(gg) - p - s * J - c * V]
        Z = {
            0: (b, d, a),
            1: (b, n, d, a),
            2: (b, d, a),
            3: (b, n, d),
            4: (b, n, g, d),
        }[m]
        ex.update(
            u=u,
            w=w,
            x=x,
            n=nn,
            X=X,
            H=H,
            h=h,
            Mx=M[0],
            My=M[1],
            Lx=L[0],
            Ly=L[1],
            a=aa,
            g=gg,
            p=p,
            J=J,
            U=U,
            V=V,
            K=K,
            one=one,
            Esc=2 * (p + J + b - d),
        )
        if m == 1:
            ex["e1"] = 2 * c * x + nn * u - 1
        return Z, eqs, signs, ex
    if m in (6, 7):
        dd = d if m == 6 else 2 * t
        p = S_(dd) / c**2
        ca = (C_(dd) - q * p) / 2
        sa = sp.sqrt(1 - ca * ca)
        cb, sb = C_(b), S_(b)
        J = (cb - k * (sb - sa)) / c
        nn = cb / (c * (1 + sb))
        H = c * c * (k / c - nn)
        Dd = 1 / c - k * H
        l = (k * Dd - ca / c) / sa
        X = (sa / c - l * ca - k * H) / 2
        x = Dd - X
        r = (1 - 2 * q * X - H) / (c * c * S_(dd) - q * C_(dd))
        z = X - r * C_(dd)
        h = H + r * S_(dd)
        eqs.append(p + s * J + k * (ca - cb) - sb)
        if m == 6:
            eqs.append(z)
        Z = (b, d) if m == 6 else (b,)
        ex.update(
            d=dd,
            p=p,
            ca=ca,
            sa=sa,
            a=sp.acos(ca),
            J=J,
            n=nn,
            H=H,
            D=Dd,
            l=l,
            X=X,
            x=x,
            r=r,
            z=z,
            h=h,
            Esc=2 * (p + J + (b - sp.acos(ca)) / c),
        )
        return Z, eqs, signs, ex
    # mode 5: unknowns a, b (lower arc), d, j (upper arc)
    ca, sa, cb, sb = C_(a), S_(a), C_(b), S_(b)
    nn = cb / (c * (1 + sb))
    H = c * c * (k / c - nn)
    Dd = 1 / c - k * H
    l = (k * Dd - ca / c) / sa
    X = (sa / c - l * ca - k * H) / 2
    x = Dd - X
    h = (1 - s * (c * X + s * H)) / c**2
    Kk = c * x + s * H
    M = (-c * Kk - s * s * X, s * Kk - q * X)
    T, F = (0, h), (X, H)
    tangent(T, M, 1, d, -1)
    tangent(F, M, 1, j, 1)
    U = C_(d - t) - C_(j - t)
    V = S_(j - t) - S_(d - t)
    p = (S_(j) - c * V + s * U) / c**2
    J = (cb - k * (sb - sa) - c * U) / c
    eqs += [
        p + s * J + k * (ca - cb) + c * V - sb,
        q * p + 2 * ca + s * V - C_(j) - c * U,
    ]
    ex.update(
        n=nn,
        H=H,
        D=Dd,
        l=l,
        X=X,
        x=x,
        h=h,
        Mx=M[0],
        My=M[1],
        U=U,
        V=V,
        p=p,
        J=J,
        Esc=2 * (p + J + j - d + (b - a) / c),
    )
    return (a, b, d, j), eqs, signs, ex


CACHE = {}


def compiled(m):
    if m in CACHE:
        return CACHE[m]
    Z, eqs, signs, ex = system(m)
    args = (k,) + Z
    Jm = sp.Matrix(eqs).jacobian(Z)
    out = dict(
        Z=Z,
        F=_lam(args, eqs),
        Fk=_lam(args, [sp.diff(e, k) for e in eqs]),
        J=_lam(args, Jm.tolist()),
        signs=[(sg, _lam(args, e)) for sg, e in signs],
        ex=ex,
        exf={nm: _lam(args, e) for nm, e in ex.items()},
        exd={
            nm: (_lam(args, sp.diff(e, k)), [_lam(args, sp.diff(e, zz)) for zz in Z])
            for nm, e in ex.items()
        },
    )
    CACHE[m] = out
    return out


def point(km, m):
    """mpmath root ordered as Z, from mid_cons (text equations, mpmath)."""
    v = MC.solve(km, m, HINT.get(m))
    HINT[m] = v
    B = MC.build(km, v, m)
    if m <= 4:
        nv1 = v[1] if len(v) > 1 else None
        zz = {0: lambda: [B["b"], B["d"], B["a"]], 1: lambda: [B["b"], nv1, B["d"], B["a"]],
              2: lambda: [B["b"], B["d"], B["a"]], 3: lambda: [B["b"], nv1, B["d"]],
              4: lambda: [B["b"], nv1, B["G"]["g"], B["d"]]}[m]()
    elif m == 5:
        G = B["G"]
        zz = [G["a"], G["b"], G["d"], G["j"]]
    else:
        G = B["G"]
        zz = [G["b"], G["d"]] if m == 6 else [G["b"]]
    return zz


HINT = {}
LADDER = (1e-14, 1e-12, 1e-10, 1e-8, 1e-7, 1e-6, 3e-6, 1e-5, 3e-5, 1e-4, 3e-4, 1e-3)


def krawczyk(k0, k1, m):
    from boxes import ball

    C = compiled(m)
    N = len(C["Z"])
    km = (mpf(k0) + mpf(k1)) / 2
    kma, kb = to_arb(km), ball(k0, k1)
    z0 = [to_arb(v) for v in point(km, m)]
    Jm = C["J"](kma, *z0)
    Mf = np.linalg.inv(
        np.array([[float(A_(Jm[i][jj]).mid()) for jj in range(N)] for i in range(N)])
    )
    M = arb_mat([[arb(float(Mf[i, jj])) for jj in range(N)] for i in range(N)])
    dk = kb - kma
    MF0 = M * arb_mat([[A_(v)] for v in C["F"](kma, *z0)])
    MFk = M * arb_mat([[A_(v)] for v in C["Fk"](kb, *z0)])
    MF = [MF0[i, 0] + MFk[i, 0] * dk for i in range(N)]
    I = arb_mat([[arb(int(i == jj)) for jj in range(N)] for i in range(N)])
    for rr in LADDER:
        rad = arb(0, rr)
        Zb = [z0[i] + rad for i in range(N)]
        JZ = arb_mat([[A_(v) for v in row] for row in C["J"](kb, *Zb)])
        Cm = I - M * JZ
        K = [
            z0[i] - MF[i] + sum((Cm[i, jj] * rad for jj in range(N)), arb(0))
            for i in range(N)
        ]
        if all((K[i] - z0[i]).abs_upper() < rr for i in range(N)):
            return kb, kma, K, z0, rr
    return kb, kma, None, z0, None


def enclose(k0, k1, m):
    """(gm, gb): quantities at the box midpoint (point Krawczyk) and mean-value enclosures on the box, or None."""
    C = compiled(m)
    N = len(C["Z"])
    kb, kma, K, z0, rr = krawczyk(k0, k1, m)
    if K is None:
        return None
    km = (mpf(k0) + mpf(k1)) / 2
    _, _, Km, _, _ = krawczyk(km, km, m)
    if Km is None:
        return None
    JZ = arb_mat([[A_(v) for v in row] for row in C["J"](kb, *K)])
    Fk = arb_mat([[-A_(v)] for v in C["Fk"](kb, *K)])
    try:
        dZ = JZ.solve(Fk)
    except ZeroDivisionError:
        return None
    dZ = [dZ[i, 0] for i in range(N)]
    dk = kb - kma
    gm, gb = {}, {}
    names = [str(zz) for zz in C["Z"]]
    for i, nm in enumerate(names):
        gm[nm] = Km[i]
        gb[nm] = K[i]
    for nm, f in C["exf"].items():
        fk, fz = C["exd"][nm]
        gm[nm] = A_(f(kma, *Km))
        tot = A_(fk(kb, *K)) + sum(
            (A_(fz[i](kb, *K)) * dZ[i] for i in range(N)), arb(0)
        )
        mv = gm[nm] + tot * dk
        direct = A_(f(kb, *K))
        lo, hi = max(mv.lower(), direct.lower()), min(mv.upper(), direct.upper())
        gb[nm] = arb(lo).union(arb(hi)) if lo <= hi else mv
    tt = kb.atan()
    tm = kma.atan()
    gb.update(k=kb, t=tt, s=tt.sin(), c=tt.cos(), q=tt.sin() * tt.cos())
    gm.update(k=kma, t=tm, s=tm.sin(), c=tm.cos(), q=tm.sin() * tm.cos())
    gb["signs"] = [bool(sg * A_(f(kb, *K)) > 0) for sg, f in C["signs"]]
    if not all(gb["signs"]):
        return None
    return gm, gb


if __name__ == "__main__":
    for m, (lo, hi) in MC.RANGES.items():
        k0 = mpf(lo)
        k1 = k0 + mpf("0.0005")
        r = enclose(k0, k1, m)
        if r is None:
            print(m, "FAIL")
            continue
        gm, gb = r
        print(
            m,
            lo,
            "Esc",
            gb["Esc"].str(10),
            "rads",
            ["%.1e" % float(gb[str(zz)].rad()) for zz in compiled(m)["Z"]],
        )
