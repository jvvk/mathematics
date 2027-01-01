"""Claude: Krawczyk enclosure of the thin.md constructions on k-boxes (own system, built from the geometry of
thin_cons). Unknowns: x and the tangency / switch angles; equations: the support equalities of thin_cons plus Codex's
root equation F (used only to define x). Branch selection (derivative signs) is certified on the enclosure."""

import numpy as np
import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, arb_mat, ctx
from mpmath import mp, mpf

ctx.prec = 160
mp.dps = 45
k = sp.symbols("k", positive=True)
x, d, a, b, H, A, B = sp.symbols("x d a b H A B")
t = sp.atan(k)
s = k / sp.sqrt(1 + k**2)
c = 1 / sp.sqrt(1 + k**2)
q = s * c
n = lambda v: (sp.sin(v), sp.cos(v))
dot = lambda u, v: u[0] * v[0] + u[1] * v[1]
dn = lambda v: (sp.cos(v), -sp.sin(v))  # d/dv n_v


def system(mode):
    y = x if mode == "S" else x - k / (1 + c)
    h = (1 - q * x) / c**2
    D = c * y + s * h
    T = (0, h)
    Er = (x, 0)
    Ol = (y, 0)
    M = (-c * D, s * D)
    Np = (-y, -k * (x + y))
    U = (-x - k * h, k * x)
    L = (s * s * y - c * c * x, -q * (x + y))
    sub = lambda u, v: (u[0] - v[0], u[1] - v[1])
    eqs, signs = [], []

    def tangent(P, C, r, v, sg):  # P.n_v = C.n_v + r, sign of d/dv (P.n_v - C.n_v)
        eqs.append(dot(sub(P, C), n(v)) - r)
        signs.append((sg, dot(sub(P, C), dn(v))))

    def switch(C1, r1, C2, r2, v):  # C1.n + r1 = C2.n + r2, d/dv (second - first) > 0
        eqs.append(dot(sub(C2, C1), n(v)) + r2 - r1)
        signs.append((1, dot(sub(C2, C1), dn(v))))

    if mode == "S":
        Z = (x, d, a, b)
        tangent(T, M, 1, d, -1)
        switch(M, 1, L, 1, a)
        tangent(Er, L, 1, b, 1)
        p = (sp.sin(a) - c * (sp.sin(a - t) - sp.sin(d - t))) / c**2
        F = (
            q * p
            + c * (sp.cos(d - t) - sp.cos(a - t))
            + sp.cos(a + 2 * t)
            - sp.cos(b + 2 * t)
            - sp.cos(b)
        )
        extra = dict(p=p, Esc=2 * (p + b - d))
    else:
        tangent(T, M, 1, d, -1)
        switch(M, 1, Np, 1 / c, a)
        tangent(Er, Np, 1 / c, b, 1)
        if mode == "D0":
            Z = (x, d, a, b, H, A, B)
            tangent(T, U, 1 / c, H, -1)
            switch(U, 1 / c, L, 1, A)
            Hh = H
        else:
            Z = (x, d, a, b, A, B)
            tangent(T, L, 1, A, -1)
            Hh = A
        tangent(Ol, L, 1, B, 1)
        S_, C_ = sp.sin, sp.cos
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
        p = R1 / q
        j = R2 / s
        Wr = (
            S_(b)
            + Zd
            - c * (S_(B + t) - S_(A + t))
            - k * (C_(a) - C_(b))
            - (S_(A - t) - S_(Hh - t)) / c
        )
        F = c * c * p + c * j - Wr
        extra = dict(
            p=p, j=j, Z=Zd, H=Hh, Esc=p + j + B - A + (A - Hh) / c + a - d + (b - a) / c
        )
    eqs.append(F)
    return Z, eqs, signs, extra


ARB = {
    "sin": lambda v: v.sin(),
    "cos": lambda v: v.cos(),
    "atan": lambda v: v.atan(),
    "sqrt": lambda v: v.sqrt(),
}


def _lam(args, exprs):
    f = sp.lambdify(args, exprs, modules=[ARB])

    def g(*vals):
        return f(*vals)

    return g


CACHE = {}


def compiled(mode):
    if mode in CACHE:
        return CACHE[mode]
    Z, eqs, signs, extra = system(mode)
    J = sp.Matrix(eqs).jacobian(Z)
    args = (k,) + Z
    out = dict(
        Z=Z,
        F=_lam(args, eqs),
        Fk=_lam(args, [sp.diff(e, k) for e in eqs]),
        J=_lam(args, J.tolist()),
        signs=[(sg, _lam(args, e)) for sg, e in signs],
        extra={
            nm: _lam(args, e) for nm, e in extra.items() if not isinstance(e, sp.Symbol)
        },
        extra_alias={nm: str(e) for nm, e in extra.items() if isinstance(e, sp.Symbol)},
    )
    CACHE[mode] = out
    return out


def A_(v):
    return v if isinstance(v, arb) else arb(v)


def point(kf, mode, x_hint=None):
    """mpmath root (x, angles) at kf from thin_run/thin_cons, ordered as Z."""
    from thin_cons import residual
    from thin_run import root

    xs = root(kf, mode, lo="0.50", hi="0.62", n=120)
    xr = xs[0] if x_hint is None else min(xs, key=lambda v: abs(v - x_hint))
    F, Esc, g, ex = residual(mpf(kf), xr, mode)
    if mode == "S":
        return [xr] + list(g["angR"])
    return [xr] + list(g["angR"]) + list(g["angL"])


def to_arb(v):
    return arb(mp.nstr(v, 45))


def krawczyk(k0, k1, mode):
    from boxes import ball

    C = compiled(mode)
    N = len(C["Z"])
    km = (mpf(k0) + mpf(k1)) / 2
    kma = to_arb(km)
    kb = ball(k0, k1)
    z0a = [to_arb(v) for v in point(km, mode)]
    Jm = C["J"](kma, *z0a)
    Mf = np.linalg.inv(
        np.array([[float(A_(Jm[i][jj]).mid()) for jj in range(N)] for i in range(N)])
    )
    M = arb_mat([[arb(float(Mf[i, jj])) for jj in range(N)] for i in range(N)])
    dk = kb - kma
    MF0 = M * arb_mat([[A_(v)] for v in C["F"](kma, *z0a)])
    MFk = M * arb_mat([[A_(v)] for v in C["Fk"](kb, *z0a)])
    MF = [MF0[i, 0] + MFk[i, 0] * dk for i in range(N)]
    for rr in (
        1e-14,
        1e-12,
        1e-10,
        1e-8,
        1e-7,
        1e-6,
        3e-6,
        1e-5,
        3e-5,
        1e-4,
        3e-4,
        1e-3,
    ):
        rad = arb(0, rr)
        Zb = [z0a[i] + rad for i in range(N)]
        JZ = arb_mat([[A_(v) for v in row] for row in C["J"](kb, *Zb)])
        Cm = (
            arb_mat([[arb(int(i == jj)) for jj in range(N)] for i in range(N)]) - M * JZ
        )
        K = [
            z0a[i] - MF[i] + sum((Cm[i, jj] * rad for jj in range(N)), arb(0))
            for i in range(N)
        ]
        if all((K[i] - z0a[i]).abs_upper() < rr for i in range(N)):
            return kb, kma, K, z0a
    return kb, kma, None, z0a


def quantities(kv, Z, mode):
    """arb dict for thin_lower.measure; kv arb (point or box), Z enclosed unknowns."""
    C = compiled(mode)
    names = [str(z) for z in C["Z"]]
    g = dict(zip(names, Z))
    t_ = kv.atan()
    g.update(t=t_, s=t_.sin(), c=t_.cos(), q=t_.sin() * t_.cos(), k=kv)
    for nm, f in C["extra"].items():
        g[nm] = f(kv, *Z)
    for nm, al in C["extra_alias"].items():
        g[nm] = g[al]
    g["signs"] = [bool(sg * A_(f(kv, *Z)) > 0) for sg, f in C["signs"]]
    return g


if __name__ == "__main__":
    for mode, k0 in (
        ("S", "0.1"),
        ("S", "0.01"),
        ("D0", "0.03"),
        ("D1", "0.1"),
        ("D1", "0.233"),
    ):
        kb, kma, K, z0 = krawczyk(mpf(k0), mpf(k0) + mpf("0.0001"), mode)
        if K is None:
            print(mode, k0, "FAIL")
            continue
        g = quantities(kb, K, mode)
        print(
            mode,
            k0,
            "rads",
            ["%.1e" % float(v.rad()) for v in K],
            "Esc",
            g["Esc"].str(12),
            "signs",
            g["signs"],
        )


DERIV = {}
def derived_exprs(mode):
    """name -> (value fn, k-partial fn, [Z-partial fns]) for every quantity the measure uses."""
    if mode in DERIV: return DERIV[mode]
    Z, eqs, signs, extra = system(mode)
    ex = {str(z): z for z in Z}
    ex.update(t=t, s=s, c=c, q=q)
    for nm, e in extra.items(): ex[nm] = e
    args = (k,) + Z
    out = {nm: (_lam(args, e), _lam(args, sp.diff(e, k)), [_lam(args, sp.diff(e, z)) for z in Z]) for nm, e in ex.items()}
    DERIV[mode] = out; return out

def enclose(k0, k1, mode):
    """(gm, gb): point quantities at the box midpoint (tight Krawczyk) and mean-value enclosures on the box.
    Returns None if either Krawczyk fails or a branch sign is not certified on the box."""
    C = compiled(mode); N = len(C['Z'])
    kb, kma, K, z0 = krawczyk(k0, k1, mode)
    if K is None: return None
    km = (mpf(k0) + mpf(k1))/2
    _, _, Km, _ = krawczyk(km, km, mode)
    if Km is None: return None
    # implicit derivative dZ/dk on the box: J dZ = -F_k
    JZ = arb_mat([[A_(v) for v in row] for row in C['J'](kb, *K)])
    Fk = arb_mat([[-A_(v)] for v in C['Fk'](kb, *K)])
    try: dZ = JZ.solve(Fk)
    except ZeroDivisionError: return None
    dZ = [dZ[i, 0] for i in range(N)]
    dk = kb - kma
    gm, gb = {}, {}
    for nm, (f, fk, fz) in derived_exprs(mode).items():
        gm[nm] = A_(f(kma, *Km))
        tot = A_(fk(kb, *K)) + sum((A_(fz[i](kb, *K))*dZ[i] for i in range(N)), arb(0))
        mv = gm[nm] + tot*dk
        direct = A_(f(kb, *K))
        # intersect the mean-value form with the direct enclosure (both valid)
        lo = max(mv.lower(), direct.lower()); hi = min(mv.upper(), direct.upper())
        gb[nm] = arb(lo).union(arb(hi)) if lo <= hi else mv
    for nm, al in C['extra_alias'].items(): gm[nm] = gm[al]; gb[nm] = gb[al]
    gb['k'] = kb; gm['k'] = kma
    signs = [bool(sg*A_(f(kb, *K)) > 0) for sg, f in C['signs']]
    if not all(signs): return None
    return gm, gb
