"""Claude: RT4 high.md assembly on [.661, .970], own code.
W(k) = min over m in [.10, .14] of V(k, m); rt4_high_paths.m_interval brackets the minimiser m*(k) by signs of V_m, so
W(k) lies in V(k, m_int) and, by the envelope theorem, W'(k) = V_k(k, m*) lies in V_k(k, m_int).
Checks on adaptive k-boxes:
1. P' > 0 and W' < 0 on [.661, .970]; Z' < 0 and W' > Z' on [.710, .970].
2. P < W at .711452419, P > W at .711452420 (so P = W exactly once, by 1);
   W < Z at .966238253, W > Z at .966238254 (once, by W' > Z');
   Z > P at .710 (then Z > P on [.661, .710] since P' > 0 > Z').
3. Hence on [.663, .711452419] min(P, W, Z) = P, on [.711452420, .966238253] it is W, on [.966238254, .9695] it is Z.
Controls: each bracket shifted by 1e-8 must fail its sign test."""

import json

import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, ctx
from mpmath import mpf

from boxes import ball
from rt4_high_paths import LEN, ks, m_interval, ms_

ctx.prec = 160
SQ = [{"sqrt": lambda v: v.sqrt()}]
P = sp.lambdify((ks,), LEN["P"], modules=SQ)
Z = sp.lambdify((ks,), LEN["Z"], modules=SQ)
V = sp.lambdify((ks, ms_), LEN["W"], modules=SQ)
dP = sp.lambdify((ks,), sp.diff(LEN["P"], ks), modules=SQ)
dZ = sp.lambdify((ks,), sp.diff(LEN["Z"], ks), modules=SQ)
dV = sp.lambdify((ks, ms_), sp.diff(LEN["W"], ks), modules=SQ)


def W_at(k0, k1):
    m = m_interval(k0, k1)
    return None if m is None else (V(ball(k0, k1), m), dV(ball(k0, k1), m))


def deriv_box(k0, k1):
    kb = ball(k0, k1)
    if not dP(kb) > 0:
        return "P'"
    w = W_at(k0, k1)
    if w is None:
        return "m interval"
    if not w[1] < 0:
        return "W'"
    if k0 >= mpf("0.710"):
        if not dZ(kb) < 0:
            return "Z'"
        if not w[1] > dZ(kb):
            return "W' > Z'"
    return "ok"


def adapt(fn, a, b, w, maxd=12):
    n, bad, k = 0, [], a
    while k < b:
        k1 = min(k + w, b)
        st = [(k, k1, 0)]
        while st:
            x0, x1, d = st.pop()
            r = fn(x0, x1)
            if r == "ok":
                n += 1
            elif d < maxd:
                st += [(x0, (x0 + x1) / 2, d + 1), ((x0 + x1) / 2, x1, d + 1)]
            else:
                bad.append((float(x0), r))
        k = k1
    return n, bad


Vm_ = sp.lambdify((ks, ms_), sp.diff(LEN["W"], ms_), modules=SQ)


Vmm_ = sp.lambdify((ks, ms_), sp.diff(LEN["W"], ms_, 2), modules=SQ)


def W_tight(x):
    """W at a point k. m_interval certifies the minimiser m* in I; m_c = a 40-digit root of V_m (any point of I works).
    Upper: W <= V(k, m_c). Lower: for m in I, V(k, m) >= V(k, m_c) - S dist, dist = max |m - m_c| on I and
    S = sup_I |V_m| <= |V_m(k, m_c)| + sup_I |V_mm| dist (mean value twice)."""
    from mpmath import diff as mdiff, findroot, mp

    kb = ball(x, x)
    with mp.workdps(40):
        Vf = sp.lambdify((ks, ms_), LEN["W"], "mpmath")
        mstar = findroot(lambda mm: mdiff(lambda z: Vf(mp.mpf(x), z), mm), mp.mpf("0.12"))
        mc = arb(mp.nstr(mstar, 38))
    # V strictly convex in m on [.10, .14] (V_mm > 0 on 64 boxes) and V_m < 0 < V_m at mc -+ 1e-12:
    # the minimiser over [.10, .14] lies in I = [mc - 1e-12, mc + 1e-12]
    if not all(Vmm_(kb, ball(mpf("0.10") + mpf("0.04") * i / 64, mpf("0.10") + mpf("0.04") * (i + 1) / 64)) > 0 for i in range(64)):
        raise ValueError("convexity")
    dl = arb("1e-12")
    if not (Vm_(kb, mc - dl) < 0 and Vm_(kb, mc + dl) > 0):
        raise ValueError("V_m signs")
    I = (mc - dl).union(mc + dl)
    if not (I.lower() <= mc.lower() and mc.upper() <= I.upper()):
        raise ValueError("m_c outside I")
    up = V(kb, mc)
    dist = max(abs(mc - arb(I.lower())), abs(arb(I.upper()) - mc))
    S = abs(Vm_(kb, mc)) + abs(Vmm_(kb, I)) * dist
    lo = up - S * dist
    return arb(lo.lower()).union(arb(up.upper()))


def pt(x):
    x = mpf(x)
    return x, x


def signs(shift=mpf(0)):
    out = {}
    a, b = mpf("0.711452419") + shift, mpf("0.711452420") + shift
    out["P < W at .711452419"] = bool(P(ball(*pt(a))) < W_tight(a))
    out["P > W at .711452420"] = bool(P(ball(*pt(b))) > W_tight(b))
    a, b = mpf("0.966238253") + shift, mpf("0.966238254") + shift
    out["W < Z at .966238253"] = bool(W_tight(a) < Z(ball(*pt(a))))
    out["W > Z at .966238254"] = bool(W_tight(b) > Z(ball(*pt(b))))
    x = mpf("0.710")
    out["Z > P at .710"] = bool(Z(ball(*pt(x))) > P(ball(*pt(x))))
    return out


if __name__ == "__main__":
    res = {"signs": signs()}
    print(res["signs"], flush=True)
    n, bad = adapt(deriv_box, mpf("0.661"), mpf("0.970"), mpf("0.001"))
    res["derivative boxes"], res["derivative fails"] = n, bad
    print("derivatives", n, bad[:3], flush=True)
    up, dn = signs(mpf("1e-8")), signs(mpf("-1e-8"))
    res["control +1e-8 breaks a lower-end sign"] = not (
        up["P < W at .711452419"] and up["W < Z at .966238253"]
    )
    res["control -1e-8 breaks an upper-end sign"] = not (
        dn["P > W at .711452420"] and dn["W > Z at .966238254"]
    )
    print(res)
    json.dump(res, open("rt4_high_assembly.json", "w"), indent=1, default=str)
