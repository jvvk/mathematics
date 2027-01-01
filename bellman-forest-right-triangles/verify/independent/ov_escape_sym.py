"""Claude: identities behind ov_escape's rows and marks, in generic symbols (sympy), with controls.
row_lemma: for the rotation whose N normal is n_v (global angle v), P is at 3pi/2 - t + v and Q at pi - t + v
(direct_escape.normals: P = pi/2 - t, Q = -t, N = pi, plus the rotation u = v + pi); with N supported by X + r_N n,
P by the mirror of Y + r_P n (mirror (x, y) -> (-x, y), arc centre mirrored), Q by E' = (-x, 0):
  G - 1 = (X + s Phi Y + O).n_v + (r_N + s r_P - 1), O = (c^2 x, -q x), Phi(x, y) = (sx + cy, cx - sy).
v_centre_mode1: V + s Phi L + O = (K + s Phi U + O) given U = L + sg m E(-B) - N(-B)/s, K = U + N(-A)/s +
  sg l E(-A), V = K + sg o E(C) - N(C), m = tan A/s, o = tan A, C = 2A + B (generic A, B, t, sg = +-1, L, l).
marks: u = 0 with (F, T, bottom): qX + s^2 H + c^2 h = 1 (definition of h); u = pi/2 + t with (bottom, E, F'):
  cx + cX + sH = 1 (definitions of x and F)."""

import json

import sympy as sp

t, v, x, A, B, Xx, Xy, Yx, Yy, rN, rP, n, cg, Lx, Ly, l = sp.symbols(
    "t v x A B Xx Xy Yx Yy rN rP n cg Lx Ly l", real=True
)
s, c = sp.sin(t), sp.cos(t)
q = s * c
nv = lambda a: (sp.sin(a), sp.cos(a))
ev = lambda a: (sp.cos(a), -sp.sin(a))
dot = lambda a, b: a[0] * b[0] + a[1] * b[1]
Phi = lambda P: (s * P[0] + c * P[1], c * P[0] - s * P[1])
O = (c**2 * x, -q * x)


def z(e):
    return sp.simplify(sp.expand_trig(sp.expand(e))) == 0


def row_lemma(coefP=None):
    sP = s if coefP is None else coefP
    phP, phQ = 3 * sp.pi / 2 - t + v, sp.pi - t + v
    G = (
        (dot((Xx, Xy), nv(v)) + rN)
        + sP * (dot((-Yx, Yy), nv(phP)) + rP)
        + c * dot((-x, 0), nv(phQ))
    )
    R = (Xx + s * Phi((Yx, Yy))[0] + O[0], Xy + s * Phi((Yx, Yy))[1] + O[1])
    return z(G - 1 - dot(R, nv(v)) - (rN + s * rP - 1))


def v_centre_mode1(sg, ctl=False):
    M = (sp.pi / 2 + t) / 2
    N_ = lambda u: nv(M + sg * u)
    E_ = lambda u: ev(M + sg * u)
    C = 2 * A + B if not ctl else 2 * A + B + sp.Rational(1, 10)
    m, o = sp.tan(A) / s, sp.tan(A)
    L = (Lx, Ly)
    U = (
        L[0] + sg * m * E_(-B)[0] - N_(-B)[0] / s,
        L[1] + sg * m * E_(-B)[1] - N_(-B)[1] / s,
    )
    K = (
        U[0] + N_(-A)[0] / s + sg * l * E_(-A)[0],
        U[1] + N_(-A)[1] / s + sg * l * E_(-A)[1],
    )
    V = (K[0] + sg * o * E_(C)[0] - N_(C)[0], K[1] + sg * o * E_(C)[1] - N_(C)[1])
    lhs = [V[i] + s * Phi(L)[i] + O[i] for i in range(2)]
    rhs = [K[i] + s * Phi(U)[i] + O[i] for i in range(2)]
    # exact zero test: with a = e^{iA}, b = e^{iB}, w = e^{it/2} every term is a Laurent polynomial times
    # 1/(a^2 + 1) (tan A); clear the denominators and expand
    a_, b_, w_ = sp.symbols("a_ b_ w_", nonzero=True)
    out = []
    for i in range(2):
        d = (lhs[i] - rhs[i]).rewrite(sp.exp)
        d = d.subs({sp.exp(sp.I * A): a_, sp.exp(-sp.I * A): 1 / a_}).subs({A: sp.log(a_) / sp.I})
        d = sp.expand(sp.powsimp(sp.expand(d.subs({B: sp.log(b_) / sp.I, t: 2 * sp.log(w_) / sp.I}))))
        out.append(sp.simplify(sp.together(d)) == 0)
    return all(out)


def marks():
    sg_ = sp.sqrt(1 - cg**2)
    xx = (1 + n * (cg * c - sg_ * s)) / (2 * c)
    X, H = xx - n * cg, n * sg_
    h = (1 - q * X - s**2 * H) / c**2
    m0 = z(q * X + s**2 * H + c**2 * h - 1)
    m1 = z(c * xx + c * X + s * H - 1)
    return m0, m1


def fixed_mark(which, ctl=False):
    """with K + s Phi U + O = 0 and U = L + sg m E(-B) - N(-B)/s (sm) or K = U + N(-A)/s + sg l E(-A) (sl):
    sm: G(L', E', K) at N angle v = M + sg u is 1 + s m sin(u - B) + cos(u - B) - 1, so at u = C = B + 2A:
        value - 1 = sin 2A (s m - tan A);
    sl: G(K', E', K) at u = -A is cos 2A + s l sin 2A, value - 1 = sin 2A (s l - tan A)."""
    m_, l_, Bq, uq = sp.symbols("m_ l_ Bq uq", real=True)
    out = []
    for sg in (1, -1):
        M = (sp.pi / 2 + t) / 2
        N_ = lambda u: nv(M + sg * u)
        E_ = lambda u: ev(M + sg * u)
        PhiN = lambda u: (s * N_(u)[0] + c * N_(u)[1], c * N_(u)[0] - s * N_(u)[1])
        if which == "sm":
            # G - 1 = (K + s Phi L + O).n_v - 1 = s (L - U).Phi n_v - 1 (row lemma, point supports)
            LmU = (-sg * m_ * E_(-Bq)[0] + N_(-Bq)[0] / s, -sg * m_ * E_(-Bq)[1] + N_(-Bq)[1] / s)
            val = s * dot(LmU, PhiN(uq)) - 1
            target = s * m_ * sp.sin(uq - Bq) + sp.cos(uq - Bq) - 1 + (sp.Rational(1, 7) if ctl else 0)
            out.append(zexp(val - target, [t, uq, Bq]))
        else:
            # G(K', E', K) - 1 = (K + s Phi K + O).n_v - 1 = s (K - U).Phi n_v - 1 with K - U = N(-A)/s + sg l E(-A),
            # at v = M - sg A (u = -A)
            KmU = (N_(-A)[0] / s + sg * l_ * E_(-A)[0], N_(-A)[1] / s + sg * l_ * E_(-A)[1])
            val = s * dot(KmU, PhiN(-A)) - 1
            target = sp.cos(2 * A) + s * l_ * sp.sin(2 * A) - 1 + (sp.Rational(1, 7) if ctl else 0)
            out.append(zexp(val - target, [t, A]))
    fin = z(sp.cos(2 * A) + s * l_ * sp.sin(2 * A) - 1 - sp.sin(2 * A) * (s * l_ - sp.tan(A)))
    return all(out) and fin


def zexp(e, syms):
    d = e.rewrite(sp.exp)
    xs = {x_: sp.log(sp.Symbol("E_" + str(x_), nonzero=True)) / sp.I for x_ in syms}
    d = sp.expand(sp.powsimp(sp.expand(d.subs(xs))))
    return sp.simplify(sp.together(d)) == 0


if __name__ == "__main__":
    res = {
        "row_lemma": row_lemma(),
        "v_centre_mode1 (+)": v_centre_mode1(1),
        "v_centre_mode1 (-)": v_centre_mode1(-1),
        "marks (u=0, u=pi/2+t)": marks(),
        "control: P weight c instead of s (must be False)": row_lemma(c),
        "control: C = 2A + B + 1/10 (must be False)": v_centre_mode1(1, ctl=True),
        "sm_mark": fixed_mark("sm"), "sl_mark": fixed_mark("sl"),
        "control sm_mark + 1/7 (must be False)": fixed_mark("sm", True),
    }
    print(res)
    ok = (
        res["row_lemma"]
        and res["v_centre_mode1 (+)"]
        and res["v_centre_mode1 (-)"]
        and all(res["marks (u=0, u=pi/2+t)"])
        and res["sm_mark"] and res["sl_mark"] and not res["control sm_mark + 1/7 (must be False)"] \
        and not res["control: P weight c instead of s (must be False)"]
        and not res["control: C = 2A + B + 1/10 (must be False)"]
    )
    res["ALL"] = bool(ok)
    json.dump(
        {k_: str(v_) for k_, v_ in res.items()},
        open("ov_escape_sym.json", "w"),
        indent=1,
    )
    print("ALL", ok)
