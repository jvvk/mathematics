"""Claude: writes direct_switch_ident.json, the exact identification of the direct.md switches 0-3 (direct_switch.py).
Switches 0-2: identify2, i.e. F_n(map(sigma(Z_o))) = sum lam_j F_o,j(sigma(Z_o)) with lam fitted from a candidate set
and the difference verified as an exact sympy zero; sigma is the exact substitution valid at the outgoing zero Po = 0
(switch 0: Aa = W - a; 1: G = R; 2: z = 0). Switch 3: identify (constant fits on (F_o, Po)) for its first rows, and
prove_switch3 (hand multipliers) for all rows. Every listed result must be True; the json carries "ALL".
Switches 4, 5 are NOT proved here: prove_switch45's sympy zero test on F4_2 (nested atan of 2 atan u) ran out of
memory (killed after 3 h, 31 Dec); those two identifications are graded numerics-only, by direct_ident_num.py
(50-digit Newton, residuals below 3.1e-40), as the paper states. Checkpointed per unit (resumable)."""

import json
import os
import time

from mpmath import mp, mpf

import direct_switch as D

OUT = "direct_switch_ident.json"


def _bp(i: int) -> str:
    return mp.nstr(mpf(D.BR[i]), 12)


UNITS = [(f"{i} sigma", lambda i=i: D.identify2(i, _bp(i))) for i in range(3)]
UNITS += [("3", lambda: D.identify(3, _bp(3))), ("3 hand", D.prove_switch3)]


def unit_ok(key: str, v) -> bool:
    if (
        key == "3"
    ):  # constant fits: fitted rows must verify; "nofit" rows are covered by "3 hand"
        return all(r[1] is True for r in v if r[0] != "nofit")
    if key.endswith("hand"):
        return all(x is True for x in v)
    return all(r[0] != "nofit" and r[1] is True for r in v)


if __name__ == "__main__":
    out = json.load(open(OUT)) if os.path.exists(OUT) else {}
    out.pop("ALL", None)
    for key, fn in UNITS:
        if key in out:
            continue
        t0 = time.time()
        out[key] = fn()
        json.dump(out, open(OUT, "w"), indent=1, default=str)
        print("unit", key, round(time.time() - t0), unit_ok(key, out[key]), flush=True)
    out["ALL"] = all(unit_ok(k, out[k]) for k, _ in UNITS)
    json.dump(out, open(OUT, "w"), indent=1, default=str)
    print("ALL", out["ALL"], flush=True)
    raise SystemExit(0 if out["ALL"] else 1)
