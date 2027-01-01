"""Claude: RT2 asymmetric branch (.5203 <= k <= .564). Own Krawczyk enclosure of system (1) in Arb, the strict tests,
and C_k = p + cG + s(beta - alpha). No Codex code."""
import sympy as sp
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, arb_mat, ctx
from mpmath import mp, mpf, findroot, sqrt as msqrt
ctx.prec = 160; mp.dps = 40
kS = sp.symbols('k')
G, l, A, B, p, h, D, m, n, y = Z = sp.symbols('G l A B p h D m n y')
r = 1/kS; s = kS/sp.sqrt(1+kS**2); c = 1/sp.sqrt(1+kS**2)
g = sp.sqrt(1-G**2); L = sp.sqrt(1-l**2); a = sp.sqrt(1-A**2); b = sp.sqrt(1-B**2)
x = h*G/g
F = [B - kS*(b-a), L - (G+p+A), l - (r*p + kS*(A-B) - (b-a) - g), l - (a - kS*p - r*G),
     x + y*L + r*(h - y*l) - c, y*L + r*h + kS*(h - y*l) - 1,
     -kS*h + s*a - m*A - y*L, -kS*D + s*A + m*a + y*l, -D - kS*h + s*b + n*B, h - kS*D - (n*b - s*B)]
Jac = sp.Matrix(F).jacobian(Z)
mods = [{'sqrt': lambda v: v.sqrt() if hasattr(v, 'sqrt') and not isinstance(v, (int, float)) else (arb(v).sqrt())}, 'math']
fF = sp.lambdify((kS,) + Z, F, modules=[{'sqrt': lambda v: arb(v).sqrt() if not isinstance(v, arb) else v.sqrt()}])
fJ_l = sp.lambdify((kS,) + Z, Jac.tolist(), modules=[{'sqrt': lambda v: arb(v).sqrt() if not isinstance(v, arb) else v.sqrt()}])
class _JW:
    def __init__(s, rows): s.rows = rows
    def __getitem__(s, ij):
        v = s.rows[ij[0]][ij[1]]
        return v if isinstance(v, arb) else arb(v)
fJ = lambda *a: _JW(fJ_l(*a))
fFm = sp.lambdify((kS,) + Z, F, modules='mpmath')
START = None
def point_solve(kf, z0=None):
    global START
    if z0 is None:
        z0 = START or [0.8, 0.3, 0.55, 0.2, 0.1, 0.1, 0.4, 0.2, 0.2, 0.3]
    sol = findroot(lambda *zz: fFm(mpf(kf), *zz), [mpf(v) for v in z0], tol=1e-35, maxsteps=200)
    START = [float(v) for v in sol]
    with mp.workdps(60):
        sol = findroot(lambda *zz: fFm(mp.mpf(repr(kf)), *zz), [mpf(v) for v in sol], tol=1e-55, maxsteps=50)
    return [mpf(v) for v in sol]
def krawczyk(k0, k1, rho=None):
    km = (mpf(k0)+mpf(k1))/2
    z0 = point_solve(float(km))
    kb = arb(str(km), str((mpf(k1)-mpf(k0))/2*(1+mpf('1e-20'))))
    z0a = [arb(str(v)) for v in z0]
    Jm = fJ(arb(str(km)), *z0a)
    Jmat = arb_mat([[Jm[i, j] for j in range(10)] for i in range(10)])
    # floating inverse as M (any matrix works for Krawczyk; use midpoints)
    import numpy as np
    Jf = np.array([[float(Jm[i, j].mid()) for j in range(10)] for i in range(10)])
    Mf = np.linalg.inv(Jf)
    M = arb_mat([[arb(float(Mf[i, j])) for j in range(10)] for i in range(10)])
    Fz0 = arb_mat([[v if isinstance(v, arb) else arb(v)] for v in fF(kb, *z0a)])
    MF = M*Fz0
    for rr in ([rho] if rho else [1e-12, 1e-10, 1e-8, 1e-6, 1e-5, 1e-4, 1e-3]):
        rad = arb(0, rr)
        Zb = [z0a[i] + rad for i in range(10)]
        JZ = fJ(kb, *Zb)
        JZm = arb_mat([[JZ[i, j] for j in range(10)] for i in range(10)])
        Cm = arb_mat([[arb(1) if i_ == j_ else arb(0) for j_ in range(10)] for i_ in range(10)]) - M*JZm
        K = [z0a[i] - MF[i, 0] + sum((Cm[i, j]*rad for j in range(10)), arb(0)) for i in range(10)]
        if all(((K[i] - z0a[i]).abs_upper() < rr) for i in range(10)):
            return kb, K
    return kb, None
def derived(kb, K):
    Gv, lv, Av, Bv, pv, hv, Dv, mv, nv, yv = K
    s_ = kb/(1+kb*kb).sqrt(); c_ = 1/(1+kb*kb).sqrt(); t = kb.atan()
    gv = (1-Gv*Gv).sqrt(); av = (1-Av*Av).sqrt(); bv = (1-Bv*Bv).sqrt(); Lv = (1-lv*lv).sqrt()
    gam = (gv/Gv).atan(); alp = (av/Av).atan(); bet = (bv/Bv).atan()
    Ck = pv + c_*Gv + s_*(bet - alp)
    tests = {'0<B': Bv > 0, 'B<A': Av - Bv > 0, 'A<G': Gv - Av > 0, 'G<s': s_ - Gv > 0, '0<l': lv > 0, 'l<s': s_ - lv > 0,
             'h>yl': hv - yv*lv > 0, 'n>0': nv > 0, 'm>0': mv > 0, 'p>0': pv > 0, 'D>0': Dv > 0, 'y>0': yv > 0,
             'gam+alp+t>pi': gam + alp + t - arb.pi() > 0}
    return Ck, tests, dict(G=Gv, l=lv, A=Av, B=Bv, p=pv, h=hv, D=Dv, m=mv, n=nv, y=yv, g=gv, a=av, b=bv, L=Lv,
                            gam=gam, alp=alp, bet=bet, s=s_, c=c_, t=t)
if __name__ == '__main__':
    for kf in ['0.5203', '0.53', '0.545', '0.556', '0.564']:
        kb, K = krawczyk(mpf(kf), mpf(kf) + mpf('0.0001'))
        if K is None: print(kf, 'KRAWCZYK FAIL'); continue
        Ck, tests, P = derived(kb, K)
        print(kf, 'C_k =', Ck.str(12), 'tests ok:', all(tests.values()), [n_ for n_, v in tests.items() if not v])
