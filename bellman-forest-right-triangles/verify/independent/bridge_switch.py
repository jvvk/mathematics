"""Claude: RT4 bridge.md switch 19 (insert mode 18 -> bridge mode 19), on the ins_switch machinery (imported and
extended, not copied): outgoing quantity Po = -sin(t + G + I) (mode 18), incoming Pn = ph = (d - b)/2 (mode 19;
u = tan(dl/2) has its sign, dl = asin(sin ph/c) - ph). Window [.5100242094, .5100242144] (4e-9 below the bracket, where the mode 18 sweep ends). Mapping at the outgoing
zero (bridge.md 'Switch from 18'): u = 0 (ph = 0), B = b = d = I (cI = cos I), z, m, d0, rho unchanged.
Relaxes, each tied to the switch sign:
  19 out (mode 18): lower 'xi span G' (g0 - G = pi - t - I - G >= 0, Po = -sin(g0 - G));
  19 in: unit-K = u, carc-E = u/c, dl = 2 atan u, carc = H - G = 2 ph: all of the sign of ph = Pn19;
         lower 'gap Bb' (b - B = dl)."""
import json
import os
import sys

import sympy as sp
from mpmath import mpf

import bridge_escape as BE
import bridge_kraw as BK
import bridge_lower as BL
import ins_kraw as IK
import ins_switch as S

S.BR[19] = "0.5100242134"
S.RELAX_O[19] = set()
S.RELAX_N[19] = {"unit-K", "carc-E", "dl", "carc", "I-B"}  # I - B = 2 asin(sin ph / c), sign of Pn = ph
S.LREL_N[19] = {"gap Bb"}
S.LREL_O[19] = {"xi span G"}  # mode 18: g0 - G = pi - t - I - G, Po19 = -sin(g0 - G) (ins_lower)
S.WLO[19] = mpf("4e-9")  # the window starts at .5100242094, where the mode 18 sweep ends
_mod0, _q0, _map0, _box0 = S.mod, S.qexpr, S.mapping, S.box_relaxed


def mod(mode):
    return BK if mode == 19 else _mod0(mode)


def qexpr(i, which):
    if i != 19:
        return _q0(i, which)
    if which == "o":
        ex = IK.system(18)[5]
        return -sp.sin(IK.t + ex["G"] + ex["I"])
    return BK.ph


def mapping(i):
    if i != 19:
        return _map0(i)
    exo = IK.system(18)[5]
    return {BK.z: IK.z, BK.m: IK.m, BK.d0: IK.d0, BK.cI: sp.cos(exo["I"]), BK.ph: sp.Integer(0), BK.rho: IK.rho}


def box_relaxed(k0, k1, mode, relax, flags=(), lrel=(), check=None, nonneg=()):
    if mode != 19:
        return _box0(k0, k1, mode, relax, flags, lrel, check, nonneg)
    st, gm, gb = BK.enclose(k0, k1, 19, relax)
    if st != "ok":
        return st
    gm["mode"] = gb["mode"] = 19
    if not (gb["ans"] < mpf("2.14")):
        return "ans"
    r = BE.escape(gb, 19)
    if r != "ok":
        return "escape " + r
    r = BL.lower_box(gm, gb, relax=lrel)
    return "ok" if r == "ok" else "lower " + r


S.mod, S.qexpr, S.mapping, S.box_relaxed = mod, qexpr, mapping, box_relaxed

if __name__ == "__main__":
    OUT = "bridge_switch.json"
    res = json.load(open(OUT)) if os.path.exists(OUT) else {}
    for i in [int(x) for x in sys.argv[1:]] or [19]:
        rep = S.window(i)
        res[str(i)] = rep
        json.dump(res, open(OUT, "w"), indent=1, default=str)
        print(i, rep, flush=True)
