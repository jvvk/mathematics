"""Claude: the switch point k_s of RT2-both (d = 0 in the sloping construction) and the bridge [k_s, .497].
1. d(.49649901103) > 0 > d(.49649901105) (Krawczyk on point-width boxes).
2. d'(k) < 0 on [.4964, .497]: implicit derivative dz/dk = -J^{-1} F_k on Krawczyk boxes (interval solve).
   Hence d > 0 below k_s and d < 0 on (k_s, .497]; k_s unique.
3. Main construction on [.49649901103, .497]: every check except the sign of g = 2s^2 - p - A (and the row-2 closed
   form, which is <= 1 iff g >= 0). By hand (both.md, re-derived): g = 0 forces (2) and then the sloping solution
   has d = 0, so g has no zero on (k_s, .497]; g(.497) > 0 (main sweep), so g > 0 there, and g(k_s) = 0.
4. Sloping construction on the straddle box [.49649901103, .49649901105] without the d > 0 test (d >= 0 for
   k <= k_s by 1-2); the main checks of 3 cover k >= k_s.
5. The one box of rt2b_lower_slope.json that fails only its d > 0 test, [.49649824523265623, .49649901103] (record
   4964), rerun without that test: d > 0 there by 1-2 (d(.49649901103) > 0 and d' < 0 on [.4964, .497])."""
import json, os, sys
import numpy as np
from flint import arb, arb_mat, ctx
from mpmath import mpf, mp
import rt2b_slope as SL
import rt2b_lower as LM, rt2b_lower_slope as LS
import rt2b_escape as EM, rt2b_escape_slope as ES
ctx.prec = 160
def dprime(k0, k1):
    kb, K = SL.krawczyk(k0, k1)
    if K is None: return None, None
    J = arb_mat([[SL.A_(v) for v in row] for row in SL.fJl(kb, *K)])
    Fk = arb_mat([[SL.A_(v)] for v in SL.fFk(kb, *K)])
    y = J.solve(-Fk)
    return K[5], y[5, 0]
if __name__ == '__main__':
    out = {}
    lo, hi = mpf('0.49649901103'), mpf('0.49649901105')
    dlo, _ = dprime(lo, lo + mpf('1e-30')); dhi, _ = dprime(hi, hi + mpf('1e-30'))
    out['k_s bracket'] = bool(dlo > 0 and dhi < 0); print('d at ends', dlo.str(5), dhi.str(5), out['k_s bracket'])
    # 2. d' < 0 on [.4964, .497]
    bad = []; k = mpf('0.4964'); n = 0
    while k < mpf('0.497'):
        k1 = min(k + mpf('0.00002'), mpf('0.497')); d, dp = dprime(k, k1); n += 1
        if dp is None or not (dp < 0): bad.append(float(k))
        k = k1
    out["d'<0 boxes"] = n; out["d'<0 fails"] = bad; print("d' < 0:", n, 'boxes, fails', bad)
    # 3. main construction on [.49649901103, .497] without the sign of g
    LM.DROP = {'p+A<2s^2 (sign used at k_s)', 'row2 start'}
    def sweep(fn, a, b, w):
        fails, cnt, k = [], 0, a
        while k < b:
            k1 = min(k + w, b); st = [(k, k1, 0)]
            while st:
                x0, x1, dd = st.pop(); r = fn(x0, x1)
                if r == 'ok': cnt += 1
                elif dd < 8: st += [(x0, (x0+x1)/2, dd+1), ((x0+x1)/2, x1, dd+1)]
                else: fails.append((float(x0), float(x1), r))
            k = k1
        return cnt, fails
    out['main lower bridge'] = sweep(LM.lower_box, lo, mpf('0.497'), mpf('0.00005')); print('main lower', out['main lower bridge'])
    out['main escape bridge'] = sweep(EM.check_box, lo, mpf('0.497'), mpf('0.0001')); print('main escape', out['main escape bridge'])
    # 4. sloping on the straddle box, no d > 0 test
    LS.SIGN_D = False
    out['slope lower straddle'] = sweep(LS.lower_box, lo, hi, hi - lo); print('slope lower straddle', out['slope lower straddle'])
    out['slope escape straddle'] = sweep(ES.check_box, lo, hi, hi - lo); print('slope escape straddle', out['slope escape straddle'])
    # 5. the waived box of rt2b_lower_slope.json, without the d > 0 test
    wlo = mpf('0.49649824523265623')
    out['slope lower waived box'] = sweep(LS.lower_box, wlo, lo, lo - wlo); print('slope lower waived box', out['slope lower waived box'])
    out['slope escape waived box'] = sweep(ES.check_box, wlo, lo, lo - wlo); print('slope escape waived box', out['slope escape waived box'])
    json.dump(out, open('rt2b_switch.json', 'w'), indent=1, default=str)
