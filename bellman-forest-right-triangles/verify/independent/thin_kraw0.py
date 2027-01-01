"""Claude: thin.md constructions on k-boxes CONTAINING 0 (S and D0), own regular reformulation.
Unknowns: S (x, d, a, b); D0 (x, d, a, b, eta, al, be) with H = d + s eta, A = a + s al, B = b + s be.
Equations that vanish identically at k = 0 are divided by s (removability f(0, Z) == 0 checked by sympy); on a box
the quotient is enclosed by the mean value theorem in k with Z fixed:
    f(k, Z)/s = (k/s) f_k(xi, Z),  xi in [0, k],  and  d/dZ (f/s) = (k/s) f_kZ(xi', Z)   (f_Z(0, Z) == 0 too).
Residual: S as thin_kraw; D0 G = R1 + R2 - k Wr (= k F for k > 0). At the root
    p = [Wr + (R1 - R2)/k]/(2 c^2),  j = [Wr - (R1 - R2)/k]/(2 c),   (R1 - R2)(0, Z) == 0 (checked)."""

import numpy as np
import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, arb_mat, ctx
from mpmath import mp, mpf

import thin_kraw as TK

ctx.prec = 160
mp.dps = 45
k = TK.k
t, s, c, q = TK.t, TK.s, TK.c, TK.q
x, d, a, b = TK.x, TK.d, TK.a, TK.b
eta, al, be = sp.symbols("eta al be")
n, dot = TK.n, TK.dot


def system0(mode):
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
    tan_ = lambda P, C, r, v: dot(sub(P, C), n(v)) - r
    sw = lambda C1, r1, C2, r2, v: dot(sub(C2, C1), n(v)) + r2 - r1
    S_, C_ = sp.sin, sp.cos
    if mode == "S":
        Z = (x, d, a, b)
        eqs = [
            (tan_(T, M, 1, d), False),
            (sw(M, 1, L, 1, a), True),
            (tan_(Er, L, 1, b), False),
        ]
        p = (S_(a) - c * (S_(a - t) - S_(d - t))) / c**2
        F = q * p + c * (C_(d - t) - C_(a - t)) + C_(a + 2 * t) - C_(b + 2 * t) - C_(b)
        eqs.append((F, False))
        derived = dict(p=(p, False), Esc=(2 * (p + b - d), False))
        return Z, eqs, derived, dict(d=d, a=a, b=b)
    H = d + s * eta
    A = a + s * al
    B = b + s * be
    Z = (x, d, a, b, eta, al, be)
    e1 = tan_(T, M, 1, d)
    e3 = tan_(Er, Np, 1 / c, b)
    eqs = [
        (e1, False),
        (sw(M, 1, Np, 1 / c, a), True),
        (e3, False),
        (tan_(T, U, 1 / c, H) - e1, True),
        (sw(U, 1 / c, L, 1, A) - sw(M, 1, Np, 1 / c, a), 2),
        (tan_(Ol, L, 1, B) - e3, True),
    ]
    R1 = (
        C_(b)
        - c * (C_(A + t) - C_(B + t))
        - (C_(H - t) - C_(A - t)) / c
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
        + Zd
        - c * (S_(B + t) - S_(A + t))
        - k * (C_(a) - C_(b))
        - (S_(A - t) - S_(H - t)) / c
    )
    eqs.append((R1 + R2 - k * Wr, False))
    derived = dict(
        Wr=(Wr, False),
        D12=(R1 - R2, "k"),
        Z=(Zd, False),
        H=(H, False),
        A=(A, False),
        B=(B, False),
    )
    return Z, eqs, derived, dict(d=d, a=a, b=b)


ARB = TK.ARB


def lam(args, e):
    return sp.lambdify(args, e, modules=[ARB])


A_ = TK.A_
_C = {}


def kind(dv):
    """False: plain; 's': divide by s; 'k': divide by k; 's2': divide by s^2 (second-order removable)."""
    if dv is False: return None
    if dv is True: return 's'
    if dv == 2: return 's2'
    return dv


def compiled0(mode):
    if mode in _C:
        return _C[mode]
    Z, eqs, derived, _ = system0(mode)
    args = (k,) + Z
    for e, dv in eqs + list(derived.values()):
        kd = kind(dv)
        if kd:
            z = sp.simplify(sp.expand_trig(e.subs(k, 0)))
            assert z == 0, ("not removable", z)
        if kd == 's2':
            z1 = sp.simplify(sp.expand_trig(sp.diff(e, k).subs(k, 0)))
            assert z1 == 0, ("not second-order removable", z1)

    def make(e, dv):
        kd = kind(dv)
        out = dict(f=lam(args, e), fZ=[lam(args, sp.diff(e, zz)) for zz in Z], kd=kd)
        if kd in ('s', 'k'):
            fk = sp.diff(e, k)
            out["fk"] = lam(args, fk)
            out["fkZ"] = [lam(args, sp.diff(fk, zz)) for zz in Z]
        if kd == 's2':
            fkk = sp.diff(e, k, 2)
            out["fkk"] = lam(args, fkk)
            out["fkkZ"] = [lam(args, sp.diff(fkk, zz)) for zz in Z]
        return out

    C = dict(
        Z=Z,
        eqs=[make(e, dv) for e, dv in eqs],
        der={nm: make(e, dv) for nm, (e, dv) in derived.items()},
    )
    _C[mode] = C
    return C


def ev(item, kv, Zv, box):
    """enclosure of the (possibly divided) quantity; box=True: mean value / Taylor remainder over hull(0, kv).
    f/s = (k/s) f_k(xi); f/k = f_k(xi); f/s^2 = (k/s)^2 f_kk(xi)/2 (f(0) = f_k(0) = 0); (k/s)^2 = 1 + k^2."""
    kd = item["kd"]
    if kd is None:
        return A_(item["f"](kv, *Zv))
    if not box:
        sv = kv/(1 + kv*kv).sqrt()
        div = {'s': sv, 'k': kv, 's2': sv*sv}[kd]
        return A_(item["f"](kv, *Zv))/div
    kh = kv.union(arb(0))
    if kd == 's': return (1 + kv*kv).sqrt()*A_(item["fk"](kh, *Zv))
    if kd == 'k': return A_(item["fk"](kh, *Zv))
    return (1 + kv*kv)*A_(item["fkk"](kh, *Zv))/2


def evZ(item, kv, Zv, i):
    kd = item["kd"]
    if kd is None:
        return A_(item["fZ"][i](kv, *Zv))
    kh = kv.union(arb(0))
    if kd == 's': return (1 + kv*kv).sqrt()*A_(item["fkZ"][i](kh, *Zv))
    if kd == 'k': return A_(item["fkZ"][i](kh, *Zv))
    return (1 + kv*kv)*A_(item["fkkZ"][i](kh, *Zv))/2


def point0(kf, mode):
    """mpmath point solution in the regular unknowns."""
    z = TK.point(kf, mode)
    if mode == "S":
        return z
    X, D_, A0, B0, H1, A1, B1 = z
    sk = mpf(kf) / mp.sqrt(1 + mpf(kf) ** 2)
    return [X, D_, A0, B0, (H1 - D_) / sk, (A1 - A0) / sk, (B1 - B0) / sk]


def krawczyk0(k0, k1, mode):
    from boxes import ball

    C = compiled0(mode)
    N = len(C["Z"])
    kb = ball(k0, k1)
    km = (mpf(k0) + mpf(k1)) / 2
    kref = km if km > 0 else mpf(k1) / 2
    z0a = [TK.to_arb(v) for v in point0(kref, mode)]
    Jm = [
        [float(evZ(e, TK.to_arb(kref), z0a, i).mid()) for i in range(N)]
        for e in C["eqs"]
    ]
    Mf = np.linalg.inv(np.array(Jm))
    M = arb_mat([[arb(float(Mf[i, jj])) for jj in range(N)] for i in range(N)])
    F0 = arb_mat([[ev(e, kb, z0a, True)] for e in C["eqs"]])
    MF = M * F0
    for rr in (1e-12, 1e-10, 1e-8, 1e-7, 1e-6, 3e-6, 1e-5, 3e-5, 1e-4):
        rad = arb(0, rr)
        Zb = [z0a[i] + rad for i in range(N)]
        JZ = arb_mat([[evZ(e, kb, Zb, i) for i in range(N)] for e in C["eqs"]])
        Cm = (
            arb_mat([[arb(int(i == jj)) for jj in range(N)] for i in range(N)]) - M * JZ
        )
        K = [
            z0a[i] - MF[i, 0] + sum((Cm[i, jj] * rad for jj in range(N)), arb(0))
            for i in range(N)
        ]
        if all((K[i] - z0a[i]).abs_upper() < rr for i in range(N)):
            return kb, K
    return kb, None


def quantities0(kv, K, mode, box):
    C = compiled0(mode)
    names = [str(z) for z in C["Z"]]
    g = dict(zip(names, K))
    tt = kv.atan()
    g.update(t=tt, s=tt.sin(), c=tt.cos(), q=tt.sin() * tt.cos(), k=kv)
    for nm, it in C["der"].items():
        g[nm] = ev(it, kv, K, box)
    if mode != "S":
        g["p"] = (g["Wr"] + g["D12"]) / (2 * g["c"] ** 2)
        g["j"] = (g["Wr"] - g["D12"]) / (2 * g["c"])
        g["Esc"] = (
            g["p"]
            + g["j"]
            + g["B"]
            - g["A"]
            + (g["A"] - g["H"]) / g["c"]
            + g["a"]
            - g["d"]
            + (g["b"] - g["a"]) / g["c"]
        )
    return g


def enclose0(k0, k1, mode):
    kb, K = krawczyk0(k0, k1, mode)
    if K is None:
        return None
    km = (mpf(k0) + mpf(k1)) / 2
    kref = km if km > 0 else mpf(k1) / 2
    _, Km = krawczyk0(kref, kref, mode)
    if Km is None:
        return None
    gb = quantities0(kb, K, mode, True)
    gm = quantities0(TK.to_arb(kref), Km, mode, False)
    gm["k"] = TK.to_arb(kref)
    return gm, gb


if __name__ == "__main__":
    for mode in ("S", "D0"):
        for k1 in ("0.000001", "0.00001"):
            r = enclose0(mpf(0), mpf(k1), mode)
            if r is None:
                print(mode, k1, "FAIL")
                continue
            gm, gb = r
            print(
                mode,
                "[0,",
                k1,
                "] Esc",
                gb["Esc"].str(12),
                "p",
                gb["p"].str(10),
                "x",
                gb["x"].str(12),
            )
