"""Claude: RT3 caps.md lower extension [k78, .46822] (both): the RT2 sloping construction (rt2b_slope) with A >= 0.
(1) A' > 0 on [.4682131924, .46822] (interval implicit derivative); (2) A(.46821319246) < 0 < A(.46821319247), so k78
is in the report's bracket and A > 0 on (k78, .46822]; (3) sloping late certificate and escape on
[.46821319246, .46822] without the A > 0 test (row-6 bound needs only 0 <= A < 2 cos b, nonstrict at k78);
(4) early orders: run3.log rows (rt3_orders.py) with bound 2.18 scaled; here E/q < 2.18 is certified."""
import json
from flint import arb, arb_mat, ctx
from mpmath import mpf
import rt2b_slope as SL, rt2b_lower_slope as LS, rt2b_escape_slope as ES
ctx.prec = 160
def A_and_dA(k0, k1):
    kb, K = SL.krawczyk(k0, k1)
    if K is None: return None, None
    J = arb_mat([[SL.A_(v) for v in row] for row in SL.fJl(kb, *K)])
    Fk = arb_mat([[SL.A_(v)] for v in SL.fFk(kb, *K)])
    dz = J.solve(-Fk)
    ca, sa, cb, sb = K[:4]; dca, dsa, dcb, dsb = (dz[i, 0] for i in range(4))
    A = cb - kb*(sb - sa); dA = dcb - (sb - sa) - kb*(dsb - dsa)
    return A, dA
out = {}
n, bad, k = 0, [], mpf('0.4682131924')
while k < mpf('0.46822'):
    k1 = min(k + mpf('0.0000005'), mpf('0.46822')); A, dA = A_and_dA(k, k1); n += 1
    if dA is None or not (dA > 0): bad.append(float(k))
    k = k1
out["A'>0"] = [n, bad]
lo, hi = mpf('0.46821319246'), mpf('0.46821319247')
Alo, _ = A_and_dA(lo, lo + mpf('1e-30')); Ahi, _ = A_and_dA(hi, hi + mpf('1e-30'))
out['A(lo)<0<A(hi)'] = bool(Alo < 0 and Ahi > 0)
print(out, flush=True)
orig_domain = LS.domain
def domain_noA(q):
    return [b for b in orig_domain(q) if b != 'A>0']
LS.domain = domain_noA; LS.SIGN_D = True
def sweep(fn, a, b, w, maxd=10):
    good, bad, k = 0, [], a
    while k < b:
        k1 = min(k + w, b); st = [(k, k1, 0)]
        while st:
            x0, x1, dd = st.pop(); r = fn(x0, x1)
            if r == 'ok': good += 1
            elif dd < maxd: st += [(x0, (x0+x1)/2, dd+1), ((x0+x1)/2, x1, dd+1)]
            else: bad.append((float(x0), float(x1), r))
        k = k1
    return good, bad
out['late lower'] = sweep(LS.lower_box, lo, mpf('0.46822'), mpf('0.000001')); print('late', out['late lower'], flush=True)
out['escape'] = sweep(ES.check_box, lo, mpf('0.46822'), mpf('0.000001')); print('escape', out['escape'], flush=True)
def scaled(k0, k1):
    kb, K = SL.krawczyk(k0, k1)
    if K is None: return 'krawczyk'
    q = SL.derived(kb, K); qq = q['s']*q['c']
    return 'ok' if q['L']/qq < arb('2.18') else 'E/q'
out['E/q<2.18'] = sweep(scaled, lo, mpf('0.46822'), mpf('0.000001')); print(out)
json.dump(out, open('rt3_caps_lower.json', 'w'), indent=1, default=str)
