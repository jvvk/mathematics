"""Claude: RT3 slope.md FIRST branch (direct, .51134 <= k <= transition ~ .52026165). Own Krawczyk system:
unknowns L,l (lambda), A,a (alpha), B,b (beta), G,g (gamma), p, n, d, y, m; equations from slope.md."""
import sympy as sp, numpy as np
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, arb_mat, ctx
from mpmath import mp, mpf, findroot
import rt2_asym as AS
ctx.prec = 160; mp.dps = 50
kS = sp.symbols('k')
Z = L, l, A, a, B, b, G, g, p, n, d, y, m = sp.symbols('L l A a B b G g p n d y m')
r = 1/kS; s = kS/sp.sqrt(1+kS**2); c = 1/sp.sqrt(1+kS**2)
c2 = c**2 - s**2; s2 = 2*s*c
D = c**2*(s*b + n*B - kS*(n*b - s*B)); H = c**2*(kS*(s*b + n*B) + n*b - s*B); x = H*G/g
Cd = c2*L - s2*l; Sd = s2*L + c2*l                      # cos, sin of delta = 2t + lambda
X = x + d*Cd; h = H + d*Sd; Tx = X + y*L; U = h - y*l
F = [L**2 + l**2 - 1, A**2 + a**2 - 1, B**2 + b**2 - 1, G**2 + g**2 - 1,
     b - r*B - a, p - 2*s*(s*L + c*l), G - kS*(a - kS*p - l), l - (r*p + kS*(A - B) - (b - a) - g), L - (G + p + A),
     Tx + r*U - c, y*L + r*h + kS*U - 1,
     -kS*H + s*a - m*A - (Tx - x), -kS*D + s*A + m*a - (U - H)]
N = len(Z)
Jac = sp.Matrix(F).jacobian(Z)
sq = {'sqrt': lambda v: arb(v).sqrt() if not isinstance(v, arb) else v.sqrt()}
fF = sp.lambdify((kS,) + Z, F, modules=[sq]); fFk = sp.lambdify((kS,) + Z, [sp.diff(f_, kS) for f_ in F], modules=[sq])
fJl = sp.lambdify((kS,) + Z, Jac.tolist(), modules=[sq]); fFm = sp.lambdify((kS,) + Z, F, modules='mpmath')
fJm = sp.lambdify((kS,) + Z, Jac, modules='mpmath')
A_ = lambda v: v if isinstance(v, arb) else arb(v)
_cache = {}
def start_from_upper(kf):
    """continuation start: RT2 asymmetric solution (d = 0) at k = .5203 (where the first branch's p equation fails
    only slightly), then Newton in k steps."""
    z = AS.point_solve(kf); G0, l0, A0, B0, p0, h0, D0, m0, n0, y0 = [mpf(v) for v in z]
    return [mp.sqrt(1-l0**2), l0, A0, mp.sqrt(1-A0**2), B0, mp.sqrt(1-B0**2), G0, mp.sqrt(1-G0**2), p0, n0, mpf('0.001'), y0, m0]
def point(kf):
    kf = mpf(kf)
    key = round(float(kf), 6)
    if not _cache:
        z = start_from_upper(0.5203)
        for kk in [mpf('0.5202'), mpf('0.519'), mpf('0.516'), mpf('0.513'), mpf('0.511')]:
            z = list(findroot(lambda *zz: fFm(kk, *zz), z, tol=1e-40, maxsteps=100))
            _cache[float(kk)] = z
    near = min(_cache, key=lambda q: abs(q - float(kf)))
    z = list(findroot(lambda *zz: fFm(kf, *zz), _cache[near], tol=1e-45, maxsteps=100))
    _cache[float(kf)] = z
    return z
def krawczyk(k0, k1):
    km = (mpf(k0) + mpf(k1))/2; z0 = point(km)
    kb = arb(str(km), str((mpf(k1) - mpf(k0))/2*(1 + mpf('1e-20')))); dk = kb - arb(str(km))
    z0a = [arb(mp.nstr(v, 48)) for v in z0]
    Jm = fJl(arb(str(km)), *z0a)
    Mf = np.linalg.inv(np.array([[float(A_(Jm[i][j]).mid()) for j in range(N)] for i in range(N)]))
    M = arb_mat([[arb(float(Mf[i, j])) for j in range(N)] for i in range(N)])
    MF0 = M*arb_mat([[A_(v)] for v in fF(arb(str(km)), *z0a)]); MFk = M*arb_mat([[A_(v)] for v in fFk(kb, *z0a)])
    MF = [MF0[i, 0] + MFk[i, 0]*dk for i in range(N)]
    for rr in (1e-14, 1e-12, 1e-10, 1e-8, 1e-6, 1e-5, 3e-5, 1e-4, 3e-4, 1e-3):
        rad = arb(0, rr); Zb = [z0a[i] + rad for i in range(N)]
        JZ = arb_mat([[A_(v) for v in row] for row in fJl(kb, *Zb)])
        Cm = arb_mat([[arb(int(i == j)) for j in range(N)] for i in range(N)]) - M*JZ
        K = [z0a[i] - MF[i] + sum((Cm[i, j]*rad for j in range(N)), arb(0)) for i in range(N)]
        if all((K[i] - z0a[i]).abs_upper() < rr for i in range(N)):
            LAST_BOX[:] = [z0a, rr]           # uniqueness holds in z0 +- rr
            return kb, K
    return kb, None
LAST_BOX = []
def derived(kb, K):
    Lv, lv, Av, av, Bv, bv, Gv, gv, pv, nv, dv, yv, mv = K
    t = kb.atan(); s_ = t.sin(); c_ = t.cos(); r_ = 1/kb
    lam, alp, bet, gam = (lv/Lv).atan(), (av/Av).atan(), (bv/Bv).atan(), (gv/Gv).atan()
    Dv = c_**2*(s_*bv + nv*Bv - kb*(nv*bv - s_*Bv)); Hv = c_**2*(kb*(s_*bv + nv*Bv) + nv*bv - s_*Bv); xv = Hv*Gv/gv
    dl = 2*t + lam
    Xv = xv + dv*dl.cos(); hv = Hv + dv*dl.sin(); Txv = Xv + yv*Lv; Uv = hv - yv*lv
    P = dict(t=t, s=s_, c=c_, r=r_, L=Lv, l=lv, A=Av, a=av, B=Bv, b=bv, G=Gv, g=gv, p=pv, n=nv, d=dv, y=yv, m=mv,
             lam=lam, alp=alp, bet=bet, gam=gam, delta=dl, D=Dv, H=Hv, x=xv, X=Xv, h=hv, Tx=Txv, U=Uv)
    P['E'] = pv + c_*Gv + s_*(bet - alp)
    P['len'] = (xv**2 + Hv**2).sqrt() + dv + yv + mv + s_*(bet - alp) + nv     # O-I, I-V, V-T, tangent, arc, tangent
    return P
if __name__ == '__main__':
    for kf in ['0.51134', '0.515', '0.52', '0.52026']:
        z = point(kf); P = derived(arb(kf), [arb(mp.nstr(v, 48)) for v in z])
        print(kf, 'E', P['E'].str(12), 'len-E', (P['len'] - P['E']).str(3), 'd', P['d'].str(5),
              'angles l<t<del<pi/2-t<gam<alp<bet', [round(float(P[q].mid()), 5) for q in ('lam', 't', 'delta', 'gam', 'alp', 'bet')])
        kb, K = krawczyk(mpf(kf), mpf(kf) + mpf('0.00005')); print('   krawczyk', K is not None)
