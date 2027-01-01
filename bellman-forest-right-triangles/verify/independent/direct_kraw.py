"""Claude: Krawczyk enclosures of the direct.md constructions (modes -1..5) on k-boxes, own sympy system built
from the text (same equations as direct_cons.py, with the angles R, G that the text fixes by a single projection
equation made unknowns, their root rule certified as a derivative sign). Certified on every box: the root (unique in
the Krawczyk box), branch signs, positive pieces, the stated angle orders, positive masses."""

import sys

import numpy as np
import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, arb_mat, ctx
from mpmath import mp, mpf

ctx.prec = 200
mp.dps = 50
k = sp.symbols("k", positive=True)
z, u, a, Aa, R, G, v0, d0, m, dd = sp.symbols("z u a Aa R G v0 d0 m dd")
t = sp.atan(k)
s = k / sp.sqrt(1 + k**2)
c = 1 / sp.sqrt(1 + k**2)
q = s * c
e = sp.pi / 2 - t
Wn = sp.pi / 2 + t
nv = lambda v: (sp.sin(v), sp.cos(v))
ev = lambda v: (sp.cos(v), -sp.sin(v))
dot = lambda x, y: x[0] * y[0] + x[1] * y[1]
sub = lambda x, y: (x[0] - y[0], x[1] - y[1])
add = lambda *xs: (sum(x[0] for x in xs), sum(x[1] for x in xs))
mul = lambda r, x: (r * x[0], r * x[1])

UNK = {
    -1: (z, Aa, a, R, G),
    0: (z, u, a, R, G),
    1: (z, u, a, R),
    2: (z, u, a, R),
    3: (z, u, a, v0, d0),
    4: (z, u, a, v0, d0, m),
    5: (z, u, a, v0, d0, m, dd),
}


def system(mode):
    w = sp.sqrt(1 - z * z)
    B = e - sp.asin(z)
    if mode < 2:
        F, d, J, xpy = B, sp.Integer(0), sp.Integer(0), 1 / (c * w)
    else:
        F, J = 2 * e - B, 2 * z
        d = dd if mode == 5 else z / (w * (1 + w))
        xpy = (1 - d * z) / c
    if mode >= 3:
        Rr = e - sp.asin(v0)
        Gg = 2 * e - Rr
        dz0, vz0 = d0, v0
    else:
        Rr = R
        Gg = G if mode <= 0 else R
        dz0 = vz0 = sp.Integer(0)
    xmy = k / (1 + c) - dz0 * vz0 / c
    x, y = (xpy + xmy) / 2, (xpy - xmy) / 2
    h = (1 - s * y) / c
    T = (0, h)
    L = (s * s * y - c * c * x, -q * (x + y))
    D0 = c * y + s * h
    M = (-c * D0, s * D0)
    Q = (-y, -k * (x + y))
    V = sub((y, 0), mul(d, ev(F)))
    uu = sp.Integer(0) if mode == -1 else u
    delta = 2 * sp.atan(uu)
    b = a + 2 * sp.atan(s * sp.sin(delta) / (1 - s * sp.cos(delta)))
    D, C = a - delta, b + delta
    if mode == -1:
        H = A = Aa
    else:
        H, A = Wn - b, Wn - a
    mm = m if mode >= 4 else uu
    K = add(M, nv(b), mul(mm, ev(b)))
    U = add(T, mul(mm / s, ev(H)), mul(-1 / s, nv(H)))
    eqs = [dot(sub(K, T), nv(D)), dot(sub(U, L), nv(A)) + 1 / s - 1]
    signs = []  # expressions that must be > 0
    if mode == 5:
        eqs[1] = dot(sub(V, U), nv(A)) - 1 / s
        eqs.append(A - B)
    Y = sub((x, 0), mul(dz0, ev(Gg)))
    dn = ev  # d/dv n_v = e_v
    if mode <= 0:
        eqs.append(dot(sub(Q, M), nv(R)) - (1 - 1 / c))
        signs.append(("R root", dot(sub(Q, M), dn(R))))
        eqs.append(dot(sub((x, 0), Q), nv(G)) - 1 / c)
        signs.append(("G root", dot(sub((x, 0), Q), dn(G))))
    elif mode <= 3:
        eqs.append(dot(sub(Y, M), nv(Rr)) - 1)
        signs.append(("R root", dot(sub(Y, M), dn(Rr))))
    else:
        eqs.append(dot(sub(Y, K), nv(C)))
        eqs.append(Rr - C)
    I = lambda a0, a1, off: (
        sp.cos(a0 + off) - sp.cos(a1 + off),
        sp.sin(a1 + off) - sp.sin(a0 + off),
    )
    l1, l2 = I(A, B, t)
    mA, mB = I(a, b, -t), I(C, Rr, -t)
    m1, m2 = mA[0] / s + mB[0], mA[1] / s + mB[1]
    if mode <= 0:
        t1, t2 = I(Rr, Gg, t)
        n1, n2 = I(Rr, Gg, 0)
    else:
        t1 = t2 = n1 = n2 = sp.Integer(0)
    if mode >= 3:
        p = 2 * v0 / s
        eqs.append(sp.cos(Gg) - c * J - c * l1)
    else:
        p = (sp.cos(Gg) - c * J - c * l1 - k * n2) / q
    j = (sp.cos(F) - s * l2 - c * m1 - t1 / c) / s
    Zd = sp.sin(F) - s * l1 - c * m2 - t2 / c
    eqs.append(
        p
        + s * J
        + c * j
        - Zd
        - (sp.sin(Gg) + (s * s * p if mode < 3 else 0) - c * l2 - k * n1)
    )
    mu = (b - a) / s + (Rr - C)
    nu = (Gg - Rr) / c if mode <= 0 else sp.Integer(0)
    ans = p + j + J + mu + nu + B - A
    # pieces (positive lengths / spans) and orders; tangencies are equations or identities (see COLDCHECK 7)
    pos = {}
    if mode == -1:
        pos["T-L"] = dot(sub(add(L, nv(A)), T), ev(A))
    else:
        pos["T-U"] = mm / s  # tangent of length m/s
        pos["Uarc"] = A - H
        if mode == 5:
            pos["U-V"] = dot(sub(V, add(U, mul(1 / s, nv(A)))), ev(A))
        else:
            pos["U-L"] = dot(sub(add(L, nv(A)), add(U, mul(1 / s, nv(A)))), ev(A))
    if mode != 5:
        pos["Larc"] = B - A
        pos["L-V"] = dot(sub(V, add(L, nv(B))), ev(B))
    pos["T-K"] = dot(sub(K, T), ev(D))
    if mode >= 4:
        pos["K-Y"] = dot(sub(Y, K), ev(C))
    else:
        pos["K-M"] = uu  # = u by the half-angle identity
        pos["Marc"] = Rr - C
        if mode <= 0:
            pos["M-Q"] = dot(sub(add(Q, mul(1 / c, nv(Rr))), add(M, nv(Rr))), ev(Rr))
            pos["Qarc"] = Gg - Rr
            pos["Q-Y"] = dot(sub(Y, add(Q, mul(1 / c, nv(Gg)))), ev(Gg))
        else:
            pos["M-Y"] = dot(sub(Y, add(M, nv(Rr))), ev(Rr))
    if mode >= 2:
        pos["d"] = d
    if mode >= 3:
        pos["d0"] = d0
    # orders t < D <= a <= b <= C <= R < e, t < H <= A <= B <= e, R <= G < e (-1, 0); masses
    pos.update(
        {
            "D-t": D - t,
            "a-D": a - D,
            "b-a": b - a,
            "C-b": C - b,
            "e-R": e - Rr,
            "H-t": H - t,
            "e-B": e - B,
            "p": p,
            "j": j,
            "Z": Zd,
            "down_right": p + s * J + c * j - Zd,
        }
    )
    if mode <= 0:
        pos["e-G"] = e - Gg
    # conditions the switch table hands to each mode, and lower-bound side conditions
    if mode == -1:
        pos["D+H-W"] = (
            D + H - Wn
        )  # N event D on the M arc (outgoing quantity cos(D+H)+s <= 0)
    if mode == 1:
        pos["Qdom"] = 1 + dot(sub(M, Q), nv(Rr)) - 1 / c  # first circle dominates at R
    if mode < 3:
        pos["spG"] = (
            2 * sp.cos(Gg + t) - s * p
        )  # deleting e: 1 + sp(sp - 2cos(G+t)) <= 1
    if mode == 5:
        pos["dw"] = d * w * (1 + w) - z
    pos["conv"] = 1 - s - (b - a) / 2  # convexity on [a, b]: s + (b-a)/2 < 1
    if mode >= 4:
        pos["m-u"] = mm - uu
    zero_ok = {
        "K-M",
        "T-U",
        "b-a",
        "a-D",
        "C-b",
        "Uarc",
        "d",
        "d0",
        "m-u",
        "Qarc",
        "Marc",
        "Larc",
    }
    extra = dict(
        ans=ans,
        p=p,
        j=j,
        J=J,
        Z=Zd,
        a=a,
        b=b,
        C=C,
        R=Rr,
        G=Gg,
        A=A,
        B=B,
        H=H,
        D=D,
        x=x,
        y=y,
        mu=mu,
        nu=nu,
    )
    extra.update(
        h=h,
        Kx=K[0],
        Ky=K[1],
        Mx=M[0],
        My=M[1],
        Qx=Q[0],
        Qy=Q[1],
        Lx=L[0],
        Ly=L[1],
        Ux=U[0],
        Uy=U[1],
        Vx=V[0],
        Vy=V[1],
        Yx=Y[0],
        Yy=Y[1],
        F=F,
        d=d,
        d0=dz0,
        u=uu,
        m=mm,
        z=z,
        t=t,
        s=s,
        c=c,
        q=q,
        k=k,
    )
    return UNK[mode], eqs, signs, pos, zero_ok, extra


ARB = {
    "sin": lambda v: v.sin(),
    "cos": lambda v: v.cos(),
    "atan": lambda v: v.atan(),
    "asin": lambda v: v.asin(),
    "acos": lambda v: v.acos(),
    "sqrt": lambda v: v.sqrt(),
    "pi": arb.pi(),
}


def _lam(args, exprs):
    return sp.lambdify(args, exprs, modules=[ARB])


CACHE = {}


def compiled(mode):
    if mode not in CACHE:
        Z, eqs, signs, pos, zero_ok, extra = system(mode)
        args = (k,) + Z
        CACHE[mode] = dict(
            Z=Z,
            F=_lam(args, eqs),
            Fk=_lam(args, [sp.diff(x, k) for x in eqs]),
            J=_lam(args, sp.Matrix(eqs).jacobian(Z).tolist()),
            signs=[(nm, _lam(args, x)) for nm, x in signs],
            pos={nm: _lam(args, x) for nm, x in pos.items()},
            zero_ok=zero_ok,
            extra={nm: _lam(args, x) for nm, x in extra.items()},
        )
    return CACHE[mode]


A_ = lambda v: v if isinstance(v, arb) else arb(v)
to_arb = lambda v: arb(mp.nstr(v, 48))


def point(kf, mode):
    """mpmath root ordered as UNK[mode], from direct_cons (own code)."""
    from direct_cons import solve

    S, sol = solve(mp.nstr(kf, 30), mode)
    vals = {
        "z": S["z"],
        "u": S["u"],
        "a": S["a"],
        "Aa": S["A"],
        "R": S["R"],
        "G": S["G"],
        "v0": S["v0"],
        "d0": S["d0"],
        "m": S["m"],
        "dd": S["d"],
    }
    return [vals[str(x)] for x in UNK[mode]]


def krawczyk(k0, k1, mode, z0=None):
    from boxes import ball

    C = compiled(mode)
    N = len(C["Z"])
    km = (mpf(k0) + mpf(k1)) / 2
    kma = to_arb(km)
    kb = ball(k0, k1)
    z0 = z0 or point(km, mode)
    # Newton polish at km in mpmath via arb midpoints
    z0a = [to_arb(v) for v in z0]
    Jm = C["J"](kma, *z0a)
    Mf = np.linalg.inv(
        np.array([[float(A_(Jm[i][j]).mid()) for j in range(N)] for i in range(N)])
    )
    M = arb_mat([[arb(float(Mf[i, j])) for j in range(N)] for i in range(N)])
    dk = kb - kma
    MF0 = M * arb_mat([[A_(v)] for v in C["F"](kma, *z0a)])
    MFk = M * arb_mat([[A_(v)] for v in C["Fk"](kb, *z0a)])
    MF = [MF0[i, 0] + MFk[i, 0] * dk for i in range(N)]
    I = arb_mat([[arb(int(i == j)) for j in range(N)] for i in range(N)])
    for rr in (
        1e-30,
        1e-24,
        1e-18,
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
        try:
            JZ = arb_mat([[A_(v) for v in row] for row in C["J"](kb, *Zb)])
        except Exception:
            continue
        Cm = I - M * JZ
        Kk = [
            z0a[i] - MF[i] + sum((Cm[i, j] * rad for j in range(N)), arb(0))
            for i in range(N)
        ]
        if all((Kk[i] - z0a[i]).abs_upper() < rr for i in range(N)):
            return kb, kma, Kk, z0a
    return kb, kma, None, z0a


POSD = {}


def pos_derivs(mode):
    """name -> (value fn, k-partial, [Z-partials]) for every sign and positivity expression (mean-value fallback)."""
    if mode not in POSD:
        Z, eqs, signs, pos, zero_ok, extra = system(mode)
        args = (k,) + Z
        allx = dict(pos)
        allx.update({nm: x for nm, x in signs})
        POSD[mode] = {nm: (_lam(args, x), _lam(args, sp.diff(x, k)), [_lam(args, sp.diff(x, zz)) for zz in Z])
                      for nm, x in allx.items()}
    return POSD[mode]


def certify_box(k0, k1, mode, relax=()):
    """'ok' or the first failure; relax: names of positivity / sign checks decided by a switch argument.
    Each check uses the direct enclosure on the Krawczyk box, and if that fails the mean-value form
    v(k_mid, Z_mid) + (v_k + grad v . dZ/dk) [k - k_mid] with dZ/dk from J dZ = -F_k on the box."""
    C = compiled(mode)
    kb, kma, Kk, z0 = krawczyk(k0, k1, mode)
    if Kk is None:
        return "krawczyk", None
    mv = {}

    def meanvalue(nm):
        if "dZ" not in mv:
            N = len(C["Z"])
            km = (mpf(k0) + mpf(k1)) / 2
            _, kmid, Km, _ = krawczyk(km, km, mode)
            JZ = arb_mat([[A_(v) for v in row] for row in C["J"](kb, *Kk)])
            Fk = arb_mat([[-A_(v)] for v in C["Fk"](kb, *Kk)])
            try:
                dZ = JZ.solve(Fk)
            except ZeroDivisionError:
                return None
            mv.update(dZ=[dZ[i, 0] for i in range(N)], Km=Km, kmid=kmid, N=N)
        if mv["Km"] is None:
            return None
        f, fk, fz = pos_derivs(mode)[nm]
        tot = A_(fk(kb, *Kk)) + sum((A_(fz[i](kb, *Kk)) * mv["dZ"][i] for i in range(mv["N"])), arb(0))
        return A_(f(mv["kmid"], *mv["Km"])) + tot * (kb - mv["kmid"])

    def good(nm, v, strict):
        if (v > 0) if strict else (v >= 0):
            return True
        w = meanvalue(nm)
        return w is not None and ((w > 0) if strict else (w >= 0))

    for nm, f in C["signs"]:
        if nm not in relax and not good(nm, A_(f(kb, *Kk)), True):
            return f"sign {nm}", None
    for nm, f in C["pos"].items():
        if nm in relax:
            continue
        v = A_(f(kb, *Kk))
        if not good(nm, v, nm not in C["zero_ok"]):
            return f"pos {nm} {v.str(5)}", None
    g = {nm: A_(f(kb, *Kk)) for nm, f in C["extra"].items()}
    return "ok", (kb, Kk, g)


if __name__ == "__main__":
    from direct_cons import RANGES

    for md in range(-1, 6) if len(sys.argv) < 2 else [int(sys.argv[1])]:
        lo, hi = map(mpf, RANGES[md])
        km = (lo + hi) / 2
        w = min(mpf("0.0001"), (hi - lo) / 4)
        st, out = certify_box(km - w / 2, km + w / 2, md)
        print(md, mp.nstr(km, 8), st, out[2]["ans"].str(10) if out else "", flush=True)


DERIV = {}


def derived_exprs(mode):
    """name -> (value fn, k-partial fn, [Z-partial fns]) for every extra quantity."""
    if mode not in DERIV:
        Z, eqs, signs, pos, zero_ok, extra = system(mode)
        args = (k,) + Z
        DERIV[mode] = {nm: (_lam(args, x), _lam(args, sp.diff(x, k)), [_lam(args, sp.diff(x, zz)) for zz in Z])
                       for nm, x in extra.items()}
    return DERIV[mode]


def enclose(k0, k1, mode, relax=()):
    """(status, gm, gb): point quantities at the midpoint and mean-value enclosures on the box, after certify_box."""
    st, out = certify_box(k0, k1, mode, relax)
    if st != "ok":
        return st, None, None
    kb, Kk, _ = out
    C = compiled(mode)
    N = len(C["Z"])
    km = (mpf(k0) + mpf(k1)) / 2
    _, kma, Km, _ = krawczyk(km, km, mode)
    if Km is None:
        return "krawczyk mid", None, None
    JZ = arb_mat([[A_(v) for v in row] for row in C["J"](kb, *Kk)])
    Fk = arb_mat([[-A_(v)] for v in C["Fk"](kb, *Kk)])
    try:
        dZ = JZ.solve(Fk)
    except ZeroDivisionError:
        return "jacobian", None, None
    dZ = [dZ[i, 0] for i in range(N)]
    dk = kb - kma
    gm, gb = {}, {}
    for nm, (f, fk, fz) in derived_exprs(mode).items():
        gm[nm] = A_(f(kma, *Km))
        tot = A_(fk(kb, *Kk)) + sum((A_(fz[i](kb, *Kk)) * dZ[i] for i in range(N)), arb(0))
        mv = gm[nm] + tot * dk
        direct = A_(f(kb, *Kk))
        lo, hi = max(mv.lower(), direct.lower()), min(mv.upper(), direct.upper())
        gb[nm] = arb(lo).union(arb(hi)) if lo <= hi else mv
    gm["mode"] = gb["mode"] = mode
    # Qdom >= 0 was certified by certify_box (direct or mean-value form) unless relaxed
    gb["Qdom_ok"] = gm["Qdom_ok"] = mode == 1 and "Qdom" not in relax
    gb["mu_ok"] = gm["mu_ok"] = mode in (4, 5) and "m-u" not in relax
    gb["dw_ok"] = gm["dw_ok"] = mode == 5 and "dw" not in relax
    return "ok", gm, gb
