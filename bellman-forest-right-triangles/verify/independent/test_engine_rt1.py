from boxes import ball
from flint import arb
from mpmath import mpf
import engine as E, rt1_rigorous as R1
def Lhi_rt1(k0, k1):
    k = ball(k0, k1)
    hm0, hm1 = R1.hroot_float(k0), R1.hroot_float(k1)
    for pad in ('1e-9','1e-8','1e-7','1e-6','1e-5'):
        hl, hh = mpf(min(hm0,hm1))-mpf(pad), mpf(max(hm0,hm1))+mpf(pad)
        if R1.F_of(k, arb(str(hl)))[0] > 0 and R1.F_of(k, arb(str(hh)))[0] < 0: break
    _, P = R1.F_of(k, ball(hl, hh))
    a,b,sa,ca,sb,cb,r,Rr = (P[n] for n in 'a b sa ca sb cb r R'.split())
    return cb - (2*(sb-sa) + (k-r)*(ca-cb))/Rr + 2*(b-a)/Rr
for kk in ['0.71', '0.75']:
    k0 = mpf(kk); k1 = k0 + mpf('1e-6')
    kb = ball(k0, k1); km = arb(str((k0+k1)/2))
    L = Lhi_rt1(k0, k1)
    dk = kb - arb('0.7')
    # Case C
    p = lambda k: arb('0.80260') - arb('0.614')*(k - arb('0.7')); q = lambda k: arb('0.115') + arb('0.82')*(k - arb('0.7'))
    T = arb('0.913') - arb('0.89')*dk
    atoms = [(lambda k: arb(0), p), (lambda k: E.PI, q)]
    left, right, W, st = E.build_lists(km, kb, atoms, T)
    t = km.atan()
    print(kk, 'C correct:', E.certify(left, right, W, L, {'late_upto': t}, {})[0],
          '| C with no left rule (should fail):', E.certify(left, right, W, L, {}, {})[0])
    # Case B (rows interpolation from R1)
    (pB, qB, wB, TB), _ = R1.interp(R1.ROWS1 if float(k1) <= 0.73 else R1.ROWS2, '0.70' if float(k1) <= 0.73 else '0.73', '0.01', kb)
    d0 = arb('0.07') if float(k1) <= 0.73 else arb('0.12')
    (pm, qm, wm, _), _ = R1.interp(R1.ROWS1 if float(k1) <= 0.73 else R1.ROWS2, '0.70' if float(k1) <= 0.73 else '0.73', '0.01', km)
    box_or_mid = lambda vb, vm: (lambda k: vb if k is kb else vm)
    atoms = [(lambda k: arb(0), box_or_mid(pB, pm)), (lambda k: E.PI, box_or_mid(qB, qm)),
             (lambda k: k.atan() - d0.atan(), box_or_mid(wB, wm))]
    left, right, W, st = E.build_lists(km, kb, atoms, TB)
    print(kk, 'B correct:', E.certify(left, right, W, L, {'early_from': t, 'late_upto': d0.atan()}, {})[0],
          '| B without delta-late (should fail):', E.certify(left, right, W, L, {'early_from': t}, {})[0],
          '| left list angles:', [round(float(e[0]), 4) for e in left])
