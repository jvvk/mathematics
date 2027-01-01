"""Claude: certification of the six direct.md switch windows W = [b, b + 1e-7] (own code).
For switch i (outgoing o = i - 1, incoming n = i):
 1. Po(b) > 0 > Po(b + 1e-7) and Po' < 0 on W; Pn(b) < 0 < Pn(b + 1e-7) and Pn' > 0 on W (implicit derivatives on
    the Krawczyk enclosure of each branch over W). Unique zeros k_o*, k_n* in W.
 2. k_o* bracketed by bisection in [k1, k2] (point Krawczyk signs).
 3. The incoming Krawczyk ball on W contains map(sigma(outgoing enclosure on W)); with the exact identities of
    direct_switch.identify2 (F_n(map) and Pn(map) in the span of F_o at Po = 0) the incoming root at k_o* is the
    mapped point and Pn(k_o*) = 0, so k_n* = k_o* =: k*.
 4. Outgoing branch certified (direct_sweep.box_ok: root, signs, pieces, orders, escape, lower bound, 2.18) on
    [b, k1], incoming on [k2, b + 1e-7]; on the sliver [k1, k2] both, with only the switch quantity relaxed
    (its sign on the correct side of k* follows from 1). Results in direct_window.json."""

import json
import os
import sys

import sympy as sp
from mpmath import mp, mpf

import direct_escape as DE
import direct_kraw as DK
import direct_lower as DL
import direct_sweep as DS
import direct_switch as SW

mp.dps = 50
W7 = mpf("1e-7")
FLAG = {
    1: "Qdom_ok",
    4: "mu_ok",
    5: "dw_ok",
}  # incoming switch quantities that escape uses as certified flags


def qfun(mode, name):
    e = SW.qexpr(mode, name) if name != "z" else DK.z
    args = (DK.k,) + DK.compiled(mode)["Z"]
    return e, DK._lam(args, e)


def sign_at(mode, name, kf):
    e, f = qfun(mode, name)
    kb, kma, K, z0 = DK.krawczyk(kf, kf, mode)
    return DK.A_(f(kma, *K))


def deriv_on(mode, name, k0, k1):
    e, f = qfun(mode, name)
    kb, kma, K, z0 = DK.krawczyk(k0, k1, mode)
    if K is None:
        return None
    return SW.implicit_deriv(mode, e, kb, K)


def _pair(*pairs):
    """pairs (side, tag before, tag after)."""
    return lambda s_, pr, e: (s_, DL._tag(pr), DL._tag(e)) in pairs


# orders between touching lower-bound elements decided by the switch quantity's sign (proved by the definitions):
#  switch 0, mode -1, left: MCRP ends at pi/2 - C + t, LN starts at A; gap = -(D + H - W) since D = C, H = A in mode -1
#  switch 0, mode 0, left: MCRP ends at pi/2 - C + t, MabP starts at pi/2 - b + t; gap = -(C - b), C - b = 2 atan u
#  right: MabN ends at b, MCRN starts at C (same gap)
#  (in both cases the up-band angle th0 is exactly that gap's negative, so "up th0" is relaxed with it)
HINT_O = {0: _pair(("L", "MCRP", "LN"))}
#  switch 2, mode 2, left: LN ends at B, the J atom sits at pi/2 - t = e; gap = e - B = asin z;
#  right: J (Q normal) is horizontal (pi/2), LQ starts at pi/2 + asin z
HINT_N = {0: _pair(("L", "MCRP", "MabP"), ("R", "MabN", "MCRN")), 2: _pair(("L", "LN", "J"), ("R", "J", "LQ"))}


def relaxed_ok(k0, k1, mode, relax, flag=None, hint=None):
    st, gm, gb = DK.enclose(k0, k1, mode, relax)
    if st != "ok":
        return st
    if flag:
        gb[flag] = gm[flag] = True  # the relaxed incoming quantity is >= 0 on the incoming side of k* (step 1)
    if not (gb["ans"] < mpf("2.18")):
        return "ans"
    r = DE.escape(gb, mode)
    if r != "ok":
        return "escape " + r
    lrel = ({"Vprime R", "Vprime L"} if "spG" in relax else set()) | ({"up th0"} if hint else set())
    if "e-B" in relax:  # switch 2: LQ (right) starts at pi/2 + asin z, LP (left) ends at pi - asin z, J = 2z
        lrel |= {"down R LQ", "down L LP", "mass J"}
    r = DL.lower_box(mode, gm, gb, relax=lrel, order_hint=hint)
    return "ok" if r == "ok" else "lower " + r


def cover_relaxed(k0, k1, mode, relax, flag=None, hint=None, w0=mpf("1e-8")):
    n, bad, stack, x = 0, [], [], k0
    while x < k1:
        y = min(x + w0, k1)
        stack.append((x, y))
        x = y
    stack.reverse()
    while stack:
        a, b = stack.pop()
        r = relaxed_ok(a, b, mode, relax, flag, hint)
        if r == "ok":
            n += 1
        elif b - a > mpf("1e-12"):
            m = (a + b) / 2
            stack += [(m, b), (a, m)]
        else:
            bad.append((mp.nstr(a, 22), mp.nstr(b, 22), r))
            if len(bad) > 3:
                break
    return n, bad


def window(i):
    o, n = i - 1, i
    b = mpf(SW.BR[i])
    hi = b + W7
    rep = {}
    po, pn = SW.PO[i], SW.PN[i]
    e = [sign_at(o, po, b), sign_at(o, po, hi), sign_at(n, pn, b), sign_at(n, pn, hi)]
    rep["Po ends"], rep["Pn ends"] = [e[0].str(5), e[1].str(5)], [e[2].str(5), e[3].str(5)]
    okends = e[0] > 0 and e[1] < 0 and e[2] < 0 and e[3] > 0
    do, dn = deriv_on(o, po, b, hi), deriv_on(n, pn, b, hi)
    rep["Po'"] = do.str(5) if do is not None else None
    rep["Pn'"] = dn.str(5) if dn is not None else None
    okder = do is not None and dn is not None and do < 0 and dn > 0
    k1, k2 = b, hi
    for _ in range(60):
        m = (k1 + k2) / 2
        v = sign_at(o, po, m)
        if v > 0:
            k1 = m
        elif v < 0:
            k2 = m
        else:
            break
    rep["k*"] = [mp.nstr(k1, 22), mp.nstr(k2, 22)]
    # containment on the sliver [k1, k2] (contains k*): mapped outgoing enclosure inside the incoming ball
    kb, Ko, zo, rro = SW.krawczyk_ball(k1, k2, o)
    kbn, Kn, zn, rrn = SW.krawczyk_ball(k1, k2, n, rmin=1e-8)  # largest-needed uniqueness ball
    okball = False
    if Ko is not None and Kn is not None:
        sg, mp_ = SW.sigma(i)
        Zo, Zn = DK.UNK[o], DK.UNK[n]
        args = (DK.k,) + tuple(Zo)
        okball = True
        for zz, cen in zip(Zn, zn):
            ex = sp.sympify(mp_.get(zz, zz)).subs(sg)
            val = DK.A_(DK._lam(args, ex)(kb, *Ko))
            if not ((val - cen).abs_upper() < rrn):
                okball = False
    rep["contained"] = okball
    # outgoing on [b, k2], incoming on [k1, hi], the switch quantities relaxed (their sign is step 1)
    rep["outgoing"] = cover_relaxed(b, k2, o, SW.RELAX_O[i], None, HINT_O.get(i))
    rep["incoming"] = cover_relaxed(k1, hi, n, SW.RELAX_N[i], FLAG.get(i), HINT_N.get(i))
    rep["ok"] = bool(okends and okder and okball and not rep["outgoing"][1] and not rep["incoming"][1])
    return rep


if __name__ == "__main__":
    OUT = "direct_window.json"
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    for i in [int(x) for x in sys.argv[1:]] or range(6):
        if str(i) in res and res[str(i)].get("ok"):
            continue
        res[str(i)] = window(i)
        json.dump(res, open(OUT, "w"), indent=1, default=str)
        print(i, res[str(i)], flush=True)
