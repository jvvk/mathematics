"""Claude: RT4 overlap.md ('Reflections near twenty degrees'), own sympy system from the text's prescription, for
Krawczyk certification with the direct_kraw routines (as bridge_kraw). Mode keys: 100 + j for sigma = +1, 200 + j for
sigma = -1, j in {3, 1, 0, 2} (the text's local mode numbers).
Scaled coordinates. e = pi/2 - t, M = (pi/2 + t)/2, n_v = (sin v, cos v), e_v = (cos v, -sin v); a signed parameter u
stands for v = M + sigma u, N(u) = n_v, E(u) = e_v; Phi(x, y) = (sx + cy, cx - sy); O = (c^2 x, -q x).
Unknowns (u-angles by their tangents): z = tan A, cg = cos g, p, J, n, m, l, o; modes 1, 3 add tD = tan D, r0;
mode 2 adds ti = tan i, tB = tan B, tC = tan C, l2. Mode 3 drops m, l (= 0) and has A = B = C.
Modes 1, 0: tan((B - A)/2) = s sin 2A/(1 - s cos 2A), C = 2A + B; modes 0, 2: D = C.
Density lambda (in u): 1/s on [A, B] (1, 0, 2); 1 on [C, D] (1, 3); 1 on [-A, -i] (2).
S0 = int lambda, I = int lambda sin(v - t), J1 = int lambda cos(v - t) (du).
Dual: cos g = cJ + cI, sin g = p + sJ + cJ1, e_g + (sp + J) n_e + Delta = E(u*); sigma = 1: u* = D, Delta = 0;
sigma = -1: u* = -B (mode 3: C), Delta = s(E(-C) - E(-D)).
Path: x = (1 + n cos(g + t))/(2c), F = (x, 0) - n e_g, T = (0, h), h = (1 - qX - s^2 H)/c^2; (L, R) = (T, F) for
sigma = 1, (F, T) for sigma = -1; a segment of length d at u is sigma d E(u); arcs U + r N(u).
  U = L + sigma m E(-B) - N(-B)/s, K = U + N(-A)/s + sigma l E(-A); mode 2: U2 = K - N(-A), K = U2 + N(-i) +
  sigma l2 E(-i); mode 3: K = L. V = K + sigma o E(C) - N(C), end = V + N(D) + sigma r0 E(D) = R.
Centres: K + s Phi U + O = 0 (not 3); U2 + s Phi K + O = 0 (2); m = tan A/s, o = tan A (1); V + s Phi L + O = 0 (3).
Mode 2 gap: s[E(i) - E(A)] + [E(A) - E(B)]/s = E(-i) - E(C).
Answer (both hands, original units) 2q(p + J + S0); half path length (scaled) must equal p + J + S0."""

import inspect
import sys

import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from mpmath import mp, mpf

import direct_kraw as DK

t, s, c, q, k = DK.t, DK.s, DK.c, DK.q, DK.k
e = sp.pi / 2 - t
M = (sp.pi / 2 + t) / 2
nv, ev, dot, sub, add, mul = DK.nv, DK.ev, DK.dot, DK.sub, DK.add, DK.mul
z, cg, p, J, n, m, l, o, tD, r0, ti, tB, tC, l2 = sp.symbols(
    "z cg p J n m l o tD r0 ti tB tC l2", real=True
)
MODES = (103, 101, 100, 102, 203, 201, 200, 202)
UNK = {}
for _sg in (100, 200):
    UNK[_sg + 3] = (z, cg, p, J, n, o, tD, r0)
    UNK[_sg + 1] = (z, cg, p, J, n, m, l, o, tD, r0)
    UNK[_sg + 0] = (z, cg, p, J, n, m, l, o)
    UNK[_sg + 2] = (z, cg, p, J, n, m, l, o, ti, tB, tC, l2)
# ranges away from the switches (overlap.md table; + read with increasing k, - with decreasing k)
RANGES = {
    103: (".35274", ".3527468"),
    101: (".3527469", ".3604718"),
    100: (".3604719", ".3613042"),
    102: (".3613043", ".363156988"),
    203: (".3802562", ".38026"),
    201: (".3754945", ".3802561"),
    200: (".3731030", ".3754944"),
    202: (".371504085", ".3731029"),
}


def Phi(P):
    return (s * P[0] + c * P[1], c * P[0] - s * P[1])


def system(mode):
    sg = 1 if mode < 200 else -1
    j = mode % 100
    N_ = lambda u: nv(M + sg * u)
    E_ = lambda u: ev(M + sg * u)
    A = sp.atan(z)
    if j == 3:
        B = C = A
        D = sp.atan(tD)
    elif j in (1, 0):
        B = A + 2 * sp.atan(s * sp.sin(2 * A) / (1 - s * sp.cos(2 * A)))
        C = 2 * A + B
        D = sp.atan(tD) if j == 1 else C
    else:
        B, C = sp.atan(tB), sp.atan(tC)
        D = C
        i_ = sp.atan(ti)

    # integrals over u of (1, sin(v - t), cos(v - t)), v = M + sg u
    def band(u0, u1, rho):
        return (
            rho * (u1 - u0),
            -rho * sg * (sp.cos(M + sg * u1 - t) - sp.cos(M + sg * u0 - t)),
            rho * sg * (sp.sin(M + sg * u1 - t) - sp.sin(M + sg * u0 - t)),
        )

    bands = []
    if j in (1, 0, 2):
        bands.append(band(A, B, 1 / s))
    if j in (1, 3):
        bands.append(band(C, D, sp.Integer(1)))
    if j == 2:
        bands.append(band(-A, -i_, sp.Integer(1)))
    S0 = sum(b_[0] for b_ in bands)
    Iint = sum(b_[1] for b_ in bands)
    J1 = sum(b_[2] for b_ in bands)
    sgn_g = sp.sqrt(1 - cg**2)
    eg = (cg, -sgn_g)
    ne = (c, s)
    eqs = [cg - c * J - c * Iint, sgn_g - (p + s * J + c * J1)]
    if sg == 1:
        ust, Dl = D, (sp.Integer(0), sp.Integer(0))
    else:
        ust = C if j == 3 else -B
        Dl = mul(s, sub(E_(-C), E_(-D)))
    vec = sub(add(add(eg, mul(s * p + J, ne)), Dl), E_(ust))
    eqs += [vec[0], vec[1]]
    x = (1 + n * (cg * c - sgn_g * s)) / (2 * c)
    F = sub((x, sp.Integer(0)), mul(n, eg))
    X, H = F
    h = (1 - q * X - s**2 * H) / c**2
    T = (sp.Integer(0), h)
    L, R = (T, F) if sg == 1 else (F, T)
    O = (c**2 * x, -q * x)
    pts = {}
    if j == 3:
        K = L
    else:
        U = add(add(L, mul(sg * m, E_(-B))), mul(-1 / s, N_(-B)))
        K = add(add(U, mul(1 / s, N_(-A))), mul(sg * l, E_(-A)))
        pts["U"] = U
        if j == 2:
            U2 = sub(K, N_(-A))
            pts["K1"] = K
            K = add(add(U2, N_(-i_)), mul(sg * l2, E_(-i_)))
            pts["U2"] = U2
    V = sub(add(K, mul(sg * o, E_(C))), N_(C))
    end = V
    end = add(end, N_(D))
    if j in (1, 3):
        end = add(end, mul(sg * r0, E_(D)))
    endR = sub(end, R)
    eqs += [endR[0], endR[1]]
    if j == 3:
        cen = add(add(V, mul(s, Phi(L))), O)
        eqs += [cen[0], cen[1]]
    else:
        cen = add(add(K, mul(s, Phi(U))), O)
        eqs += [cen[0], cen[1]]
    if j == 2:
        c2 = add(add(U2, mul(s, Phi(K))), O)
        eqs += [c2[0], c2[1]]
        gap = sub(
            add(mul(s, sub(E_(i_), E_(A))), mul(1 / s, sub(E_(A), E_(B)))),
            sub(E_(-i_), E_(C)),
        )
        eqs += [gap[0], gap[1]]
    if j == 1:
        eqs += [m - z / s, o - z]
    # pieces and orders
    pos = {
        "p": p,
        "J": J,
        "n": n,
        "o": o,
        "A": A,
        "g-e": sp.acos(cg) - e,
        "pi/2-g": sp.pi / 2 - sp.acos(cg),
        "e-(M+D)": e - (M + D),
        "(M-D)-t": M - D - t,
        "x": x,
        "h": h,
        "H": H,
    }
    if j != 3:
        pos.update({"m": m, "l": l, "B-A": B - A, "C-B": C - B})
    if j in (1, 3):
        pos.update({"r0": r0, "D-C": D - C})
    if j == 2:
        pos.update({"l2": l2, "i": i_, "A-i": A - i_})
    half = o + n + (D - C) + (r0 if j in (1, 3) else 0)
    if j != 3:
        half += m + l + (B - A) / s
    if j == 2:
        half += (A - i_) + l2
    ans = 2 * q * (p + J + S0)
    extra = dict(
        ans=ans,
        S0=S0,
        I=Iint,
        J1=J1,
        half=half,
        A=A,
        B=B,
        C=C,
        D=D,
        x=x,
        X=X,
        H=H,
        h=h,
        g=sp.acos(cg),
        Kx=K[0],
        Ky=K[1],
        Vx=V[0],
        Vy=V[1],
        p=p,
        J=J,
        n=n,
        m=(m if j != 3 else 0),
        l=(l if j != 3 else 0),
        o=o,
        r0=(r0 if j in (1, 3) else 0),
        t=t,
        s=s,
        c=c,
        q=q,
        k=k,
        sg=sg,
    )
    if j != 3:
        extra.update(Ux=pts["U"][0], Uy=pts["U"][1])
    if j == 2:
        extra.update(
            U2x=pts["U2"][0],
            U2y=pts["U2"][1],
            K1x=pts["K1"][0],
            K1y=pts["K1"][1],
            i=i_,
            l2=l2,
        )
    return UNK[mode], eqs, [], pos, set(), extra


A_, to_arb = DK.A_, DK.to_arb
ARB = dict(DK.ARB, tan=lambda v: v.tan(), cot=lambda v: v.cos() / v.sin())


def _lam(args, exprs):
    return sp.lambdify(args, exprs, modules=[ARB])


# Codex's starting guesses (over.py guess(); numbers only, used to seed Newton)
GUESS = {
    (1, 3): [0.011, 0.14, 0.89, 0.11, 0.2, 0.12, 0.05, 0.16],
    (1, 1): [0.011, 0.14, 0.89, 0.11, 0.2, 0.15, 0.22, 0.12, 0.05, 0.16],
    (1, 0): [0.011, 0.14, 0.89, 0.11, 0.2, 0.15, 0.22, 0.12],
    (1, 2): [
        0.017,
        0.14,
        0.9,
        0.107,
        0.205,
        0.11,
        0.02,
        0.69,
        0.007,
        0.036,
        0.062,
        0.02,
    ],
    (-1, 3): [0.01, 0.12, 0.9, 0.11, 0.28, 0.14, 0.05, 0.16],
    (-1, 1): [0.01, 0.12, 0.9, 0.11, 0.28, 0.12, 0.19, 0.14, 0.05, 0.16],
    (-1, 0): [0.01, 0.12, 0.9, 0.11, 0.28, 0.12, 0.19, 0.14],
    (-1, 2): [
        0.017,
        0.14,
        0.91,
        0.12,
        0.23,
        0.49,
        0.02,
        0.2,
        0.008,
        0.036,
        0.062,
        0.02,
    ],
}
_ROOTS = {}


def _F(mode):
    Z_, eqs, *_r = system(mode)
    return sp.lambdify((k,) + Z_, eqs, "mpmath")


def point(kf, mode):
    """mpmath root, continued in steps of 2e-4 from the nearest cached root (seeded at the range middle)."""
    kf = mpf(kf)
    F = _F(mode)
    cache = _ROOTS.setdefault(mode, {})
    if not cache:
        lo, hi = map(mpf, RANGES[mode])
        km = (lo + hi) / 2
        sg = 1 if mode < 200 else -1
        x0 = GUESS[(sg, mode % 100)]
        from scipy.optimize import root as _root

        Fn = sp.lambdify((k,) + system(mode)[0], system(mode)[1], "numpy")
        sol = _root(lambda v: Fn(float(km), *v), x0, tol=1e-13)
        x = [mpf(float(v)) for v in sol.x]
        x = list(mp.findroot(lambda *a: F(km, *a), x, tol=mpf(10) ** -40, maxsteps=80))
        cache[km] = x
    kn = min(cache, key=lambda kk: abs(kk - kf))
    x = cache[kn]
    nst = int(abs(kf - kn) / mpf("2e-4")) + 1
    for i_ in range(1, nst + 1):
        kk = kn + (kf - kn) * i_ / nst
        x = list(mp.findroot(lambda *a: F(kk, *a), x, tol=mpf(10) ** -40, maxsteps=80))
    cache[kf] = x
    return x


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
exec(inspect.getsource(__import__("bridge_kraw").krawczyk), globals())


if __name__ == "__main__":
    mp.dps = 40
    for mode in [int(a) for a in sys.argv[1:]] or MODES:
        lo, hi = map(mpf, RANGES[mode])
        for kf in (lo, (lo + hi) / 2, hi):
            x = point(kf, mode)
            Z_, eqs, _s, pos, _z, ex = system(mode)
            sb = {k: kf, **dict(zip(Z_, x))}
            ev_ = lambda w: sp.N(sp.sympify(w).subs(sb), 25)
            a_, hl, ssum = (
                ev_(ex["ans"]),
                ev_(ex["half"]),
                ev_(ex["p"] + ex["J"] + ex["S0"]),
            )
            print(
                mode,
                mp.nstr(kf, 12),
                "ans",
                mp.nstr(a_, 18),
                "half - (p+J+S0)",
                mp.nstr(hl - ssum, 5),
                "neg pos:",
                {nm: mp.nstr(ev_(v), 5) for nm, v in pos.items() if ev_(v) < 1e-12},
                flush=True,
            )
