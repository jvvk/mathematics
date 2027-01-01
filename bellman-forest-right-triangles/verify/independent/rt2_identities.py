"""Verify, to ~1e-40 at sample k, the unit-sum identities the RT2 sharp-weight hand argument uses (ordinary case),
with sums formed by engine2 from the measure (no Codex arrays)."""
from flint import arb, ctx
import engine2 as E2, rt2_direct as m
ctx.prec = 200
def hroot_hp(kf):
    k = arb(repr(kf)); h0, h1 = arb(repr(m.hroot(kf) - 1e-9)), arb(repr(m.hroot(kf) + 1e-9))
    f0, f1 = m.sys1(k, h0)[0], m.sys1(k, h1)[0]
    for _ in range(60):   # secant
        h2 = h1 - f1*(h1 - h0)/(f1 - f0); h0, f0, h1, f1 = h1, f1, h2, m.sys1(k, h2)[0]
        if abs(float(f1.mid())) < 1e-55: break
    return k, h1
def run(kf, qscale=1):
    k, h = hroot_hp(kf); F, L, P = m.sys1(k, h)
    R = 1/k + k; a, b, w = P['a'], P['b'], P['w']; d = b - 2*w
    q = (2*a.sin() - 2*k.atan().cos()*w.sin())/R*qscale
    p = a.cos() - 2*(b.sin() - a.sin() + k*(a.cos() - b.cos()))/R - (2*a.sin() - 2*k.atan().cos()*w.sin())/R
    f = lambda v: (lambda kk: v)
    atoms = [(f(arb(0)), f(p), 'p'), (f(E2.PI), f(q), 'q'), (lambda kk: kk.atan(), f(2*w.sin()/R), 'a1'), (lambda kk: E2.PI + kk.atan(), f(2*w.sin()/R), 'a2')]
    bands = [(f(a), f(d), f(1/R), 'B1'), (f(E2.PI + a), f(E2.PI + d), f(1/R), 'B2')]
    left, right, W = E2.build(k, k, atoms, bands, 2*a.sin(), {'L': [], 'R': []})
    def S(lst, i, j):
        return (sum((e.vec[0] for e in lst[i:j]), arb(0)), sum((e.vec[1] for e in lst[i:j]), arb(0)))
    iq = next(n for n, e in enumerate(left) if 'q' in e.tags); ip = next(n for n, e in enumerate(right) if 'p' in e.tags)
    chk = {
        'mass W = L': W - L,
        'left 0..q = (c_b, s_b) x': S(left, 0, iq+1)[0] - b.cos(), 'left 0..q y': S(left, 0, iq+1)[1] - b.sin(),
        'left full = (c_a,-s_a) x': S(left, 0, len(left))[0] - a.cos(), 'y': S(left, 0, len(left))[1] + a.sin(),
        'right full x': S(right, 0, len(right))[0] - a.cos(), 'right full y': S(right, 0, len(right))[1] + a.sin(),
        'right p..down = (c_b,-s_b) x': S(right, ip, len(right))[0] - b.cos(), 'right p..down y': S(right, ip, len(right))[1] + b.sin(),
        'right a2..down = (c_d,-s_d) x': S(right, ip-1, len(right))[0] - d.cos(), 'right a2..down y': S(right, ip-1, len(right))[1] + d.sin(),
    }
    return max(abs(float(v.mid())) for v in chk.values()), {n: float(v.mid()) for n, v in chk.items() if abs(float(v.mid())) > 1e-35}
for kf in [0.578, 0.6, 0.63, 0.66, 0.6705, 0.68, 0.699]:
    print(kf, 'max residual %.1e' % run(kf)[0], '| q*1.01:', '%.1e' % run(kf, arb('1.01'))[0])
