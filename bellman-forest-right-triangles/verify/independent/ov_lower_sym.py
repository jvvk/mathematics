"""Claude: identities behind ov_lower (overlap.md 'Lower bound'), generic symbols, with controls.
Rows: the text's per-list forces from the rotated normals: at rotation 0 (p): Q -> (q, c^2) on L at angle t; mirror P'
-> s n_e on L; at rotation pi/2 + t (J): N -> n_e on L; mirror Q' at -(pi/2 + t) -> (c, 0) on L; at pi + v (lambda):
N -> n_v (R side), Q -> c (sin(v - t), -cos(v - t)) (L side, outward), P -> s n_{pi/2 + t - v} on L (outward).
S1: (cJ, 0) + c (I, -J1) + (0, -p - sJ) - e_g = (-eq0, eq1), eq0 = cos g - cJ - cI, eq1 = sin g - p - sJ - cJ1.
S2: S1-sum + (sp + J) n_e + Delta - E(u*) is the vector dual residual (definition).
S3: int_{u0}^{u1} N(u) du = -sg (E(u1) - E(u0)) = 2 sin(w/2) n_{v_mid} (w = u1 - u0, v = M + sg u).
S4: |T0 + s D|^2 - 1 = 4 s sin(w/2) [s sin(w/2) - sin(delta + w/2)] for T0 = e_{v0}, D = -2 sin(w/2) ... i.e.
    T0.D = -2 sin(w/2) sin(delta + w/2), |D| = 2 sin(w/2); T0.n_{vm} = sin(vm - v0).
S5: modes 1, 0 (both signs): E(C) - E(-A) + (E(A) - E(B))/s = 0 when tan((B - A)/2) = s sin 2A/(1 - s cos 2A) and
    C = 2A + B (the chord formula)."""

import json

import sympy as sp

t, v, u0, u1, A, w, dl, v0, vm = sp.symbols("t v u0 u1 A w dl v0 vm", real=True)
s, c = sp.sin(t), sp.cos(t)
q = s * c
M = (sp.pi / 2 + t) / 2
nv = lambda a: (sp.sin(a), sp.cos(a))
ev = lambda a: (sp.cos(a), -sp.sin(a))
dot = lambda a, b: a[0] * b[0] + a[1] * b[1]


def z(e):
    return sp.simplify(sp.expand_trig(sp.expand(e))) == 0


def zexp(e, syms):
    """exact zero test by exponentials: each symbol x in syms -> e^{ix}."""
    d = e.rewrite(sp.exp)
    xs = {}
    for x_ in syms:
        y_ = sp.Symbol("E_" + str(x_), nonzero=True)
        xs[x_] = sp.log(y_) / sp.I
    d = sp.expand(sp.powsimp(sp.expand(d.subs(xs))))
    return sp.simplify(sp.together(d)) == 0


def rows():
    # natural normals P, Q, N (scaled: times q) and their mirrors, rotated by u (engine2.rot: n_phi -> n_{phi+u})
    P, Q, N = (sp.pi / 2 - t), (-t), sp.pi
    scale = {P: s, Q: c, N: sp.Integer(1)}
    rot = lambda ph, u: nv(ph + u)
    out = lambda V: (-V[0], V[1])  # L side outward
    ok = []
    ok.append(
        z(c * out(rot(Q, 0))[0] - q) and z(c * out(rot(Q, 0))[1] - c**2)
    )  # p: Q at 0 on L
    mirP = lambda u: nv(
        -P + u
    )  # engine2 mirror set: the reflected normal n_{-phi}, then rotated by u
    ok.append(
        all(z(s * out(mirP(0))[i] - s * nv(sp.pi / 2 - t)[i]) for i in range(2))
    )  # p': s n_e on L
    ok.append(
        all(z(out(rot(N, sp.pi / 2 + t))[i] - nv(sp.pi / 2 - t)[i]) for i in range(2))
    )  # J: N -> n_e on L
    mirQ = nv(-Q - (sp.pi / 2 + t))
    ok.append(z(c * out(mirQ)[0] - c) and z(c * out(mirQ)[1]))  # J': (c, 0) on L
    ok.append(
        all(z(rot(N, sp.pi + v)[i] - nv(v)[i]) for i in range(2))
    )  # lambda: N -> n_v (R)
    Qv = out(rot(Q, sp.pi + v))
    ok.append(z(Qv[0] - sp.sin(v - t)) and z(Qv[1] + sp.cos(v - t)))  # Q on L
    Pv = out(rot(P, sp.pi + v))
    ok.append(
        all(z(Pv[i] - nv(sp.pi / 2 + t - v)[i]) for i in range(2))
    )  # P -> n_{pi/2+t-v} (L)
    return all(ok)


def S1():
    cJ, I, J1, p, J, cg, sg_ = sp.symbols("cJ I J1 p J cg sg_")
    Jv = sp.Symbol("Jv")
    S = (c * Jv + c * I, -c * J1 - p - s * Jv)
    eq0 = cg - c * Jv - c * I
    eq1 = sg_ - (p + s * Jv + c * J1)
    return z(S[0] - cg + eq0) and z(S[1] + sg_ - eq1)


def S3(sg):
    E_ = lambda u: ev(M + sg * u)
    N_ = lambda u: nv(M + sg * u)
    uu = sp.Symbol("uu", real=True)
    I_ = [sp.integrate(N_(uu)[i], (uu, u0, u1)) for i in range(2)]
    a = all(zexp(I_[i] + sg * (E_(u1)[i] - E_(u0)[i]), [t, u0, u1]) for i in range(2))
    vmid = M + sg * (u0 + u1) / 2
    b = all(
        zexp(I_[i] - 2 * sp.sin((u1 - u0) / 2) * nv(vmid)[i], [t, u0, u1])
        for i in range(2)
    )
    return a and b


def S4(ctl=False):
    a = z(dot(ev(v0), nv(vm)) - sp.sin(vm - v0))
    # with T0.D = -2 sin(w/2) sin(dl + w/2), |D|^2 = 4 sin(w/2)^2:
    sv = sp.Symbol("sv", positive=True)
    TD = -2 * sp.sin(w / 2) * sp.sin(dl + w / 2)
    D2 = 4 * sp.sin(w / 2) ** 2
    lhs = 2 * sv * TD + sv**2 * D2
    rhs = (
        4
        * sv
        * sp.sin(w / 2)
        * (sv * sp.sin(w / 2) - sp.sin(dl + w / 2))
        * (1 if not ctl else 2)
    )
    return a and z(lhs - rhs)


def S5(sg, ctl=False):
    E_ = lambda u: ev(M + sg * u)
    h = sp.atan(s * sp.sin(2 * A) / (1 - s * sp.cos(2 * A)))
    B = A + 2 * h
    C = 2 * A + B + (sp.Rational(1, 50) if ctl else 0)
    out = []
    for i in range(2):
        e = E_(C)[i] - E_(-A)[i] + (E_(A)[i] - E_(B)[i]) / s
        # write everything in e^{iA}, e^{ih}, e^{it/2} with tan h = s sin 2A/(1 - s cos 2A) as a relation:
        # e^{2ih} = (1 - s e^{-2iA}) / (1 - s e^{2iA}) (argument of 1 - s e^{-2iA}... ) -> check numerically
        # exactly via the substitution h -> its definition and a rational parametrisation
        out.append(e)
    # exact check: substitute A = atan(a), t = 2 atan(T) (rational in a, T) after expanding the trig of h
    a_, T_ = sp.symbols("a_ T_", positive=True)
    res = []
    for e in out:
        f = sp.expand_trig(e)
        f = f.subs({t: 2 * sp.atan(T_)}).subs({A: sp.atan(a_)})
        f = sp.simplify(sp.together(sp.expand_trig(f)))
        res.append(f == 0)
    return all(res), [
        sp.N(e.subs({A: sp.Rational(3, 100), t: sp.Rational(33, 100)}), 30) for e in out
    ]


if __name__ == "__main__":
    r = {
        "rows": rows(),
        "S1": S1(),
        "S3 (+)": S3(1),
        "S3 (-)": S3(-1),
        "S4": S4(),
        "control S4 x2 (False)": S4(True),
    }
    for sg in (1, -1):
        ok, num = S5(sg)
        r[f"S5 ({'+' if sg == 1 else '-'})"] = ok
        r[f"S5 numeric ({'+' if sg == 1 else '-'})"] = [str(x_) for x_ in num]
    okc, numc = S5(1, ctl=True)
    r["control S5 C + 1/50 (False)"] = okc
    r["control S5 numeric"] = [str(x_) for x_ in numc]
    print(r)
    allok = (
        all(
            r[k_] for k_ in ("rows", "S1", "S3 (+)", "S3 (-)", "S4", "S5 (+)", "S5 (-)")
        )
        and not r["control S4 x2 (False)"]
        and not r["control S5 C + 1/50 (False)"]
    )
    r["ALL"] = allok
    json.dump(
        {k_: str(v_) for k_, v_ in r.items()}, open("ov_lower_sym.json", "w"), indent=1
    )
    print("ALL", allok)
