"""Claude: sign of C_k - V_k on [.556, .564] outside a 2e-6 window around the reported k_c bracket."""
from mpmath import mpf
import rt2_asym as AS, rt2_lower_aux as LA
def sgn(k0, k1, d=0):
    kb, K = AS.krawczyk(k0, k1)
    C = AS.derived(kb, K)[0]; V = LA.V_enclose(k0, k1)[1]
    if (C - V) < 0: return -1
    if (C - V) > 0: return 1
    if d > 14: return None
    mm = (k0 + k1)/2; a, b = sgn(k0, mm, d+1), sgn(mm, k1, d+1)
    return a if a == b else None
KLO, KHI = mpf('0.558464244842528') - mpf('1e-6'), mpf('0.558464248657226') + mpf('1e-6')
neg = all(sgn(mpf('0.556') + i*(KLO - mpf('0.556'))/40, mpf('0.556') + (i+1)*(KLO - mpf('0.556'))/40) == -1 for i in range(40))
pos = all(sgn(KHI + i*(mpf('0.564') - KHI)/40, KHI + (i+1)*(mpf('0.564') - KHI)/40) == 1 for i in range(40))
print('C < V on [.556, kc_lo - 1e-6]:', neg, '| C > V on [kc_hi + 1e-6, .564]:', pos)
from flint import arb
kl, kh = float(KLO + mpf('1e-6')), float(KHI - mpf('1e-6'))
for kf in (kl, kh):
    z = AS.point_solve(kf); C = AS.derived(arb(repr(kf)), [arb(str(v)) for v in z])[0]
    V = LA.poly_F(arb(repr(kf)), arb(repr(LA.zroot(kf))))[1]
    print('at bracket end', kf, 'C - V = %.3e' % float((C - V).mid()))
raise SystemExit(0 if neg and pos else 1)
