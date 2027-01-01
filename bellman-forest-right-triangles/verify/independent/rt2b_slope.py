"""Claude: RT2-both sloping construction (both.md, extension .46822 <= k <= k_s), own code.
Unknowns ca, sa, cb, sb (angles a, b), h, d. Equations: unit circles, (2) twice, the two linear tangency equations.
Krawczyk enclosure on k-boxes (mean-value form in k), then derived quantities."""
import sympy as sp, numpy as np
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, arb_mat, ctx
from mpmath import mp, mpf, findroot
ctx.prec = 160; mp.dps = 50
kS = sp.symbols('k')
Z = ca, sa, cb, sb, h, d = sp.symbols('ca sa cb sb h d')
r = 1/kS; R = r + kS; s = kS/sp.sqrt(1+kS**2); c = 1/sp.sqrt(1+kS**2)
C2 = c**2 - s**2; S2 = 2*s*c
F = [ca**2 + sa**2 - 1, cb**2 + sb**2 - 1,
     sb + kS*cb - S2 - kS/2,
     ca - kS*sa - (cb - kS*sb + sp.Rational(1, 2) - 2*s**2),
     (1 - r*h + d*C2)*sa + (s - h + kS*d*C2)*ca - s,
     (c + (kS - r)*h + d*(C2 - kS*S2))*sb + (s - 2*h + d*(kS*C2 + S2))*cb - s]
N = len(Z)
Jac = sp.Matrix(F).jacobian(Z)
sq = {'sqrt': lambda v: arb(v).sqrt() if not isinstance(v, arb) else v.sqrt()}
fF = sp.lambdify((kS,) + Z, F, modules=[sq]); fFk = sp.lambdify((kS,) + Z, [sp.diff(f, kS) for f in F], modules=[sq])
fJl = sp.lambdify((kS,) + Z, Jac.tolist(), modules=[sq]); fFm = sp.lambdify((kS,) + Z, F, modules='mpmath')
A_ = lambda v: v if isinstance(v, arb) else arb(v)
def point(kf):
    kf = mpf(kf); t = mp.atan(kf); s_, c_ = mp.sin(t), mp.cos(t)
    v = c_*(mp.sin(2*t) + kf/2); bt = mp.pi - mp.asin(v) if False else None
    # (sin(b+t), cos(b+t)) = (v, -sqrt(1-v^2)): b + t in (pi/2, pi)
    b = mp.pi - mp.asin(v) - t
    rhs = mp.cos(b) - kf*mp.sin(b) + mpf(1)/2 - 2*s_**2
    a = mp.acos(c_*rhs) - t                       # cos(a+t) = c*rhs, sin(a+t) > 0
    z0 = [mp.cos(a), mp.sin(a), mp.cos(b), mp.sin(b), mpf('0.28'), mpf('0.0')]
    lin = lambda hh, dd: fFm(kf, z0[0], z0[1], z0[2], z0[3], hh, dd)[4:]
    sol = findroot(lambda hh, dd: lin(hh, dd), (mpf('0.28'), mpf('0.001')))
    return [z0[0], z0[1], z0[2], z0[3], sol[0], sol[1]]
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
            return kb, K
    return kb, None
def derived(kb, K):
    cav, sav, cbv, sbv, hv, dv = K
    t = kb.atan(); s_ = t.sin(); c_ = t.cos(); r_ = 1/kb; R_ = r_ + kb
    C2v = (2*t).cos(); S2v = (2*t).sin()
    a = (sav/cav).atan(); b = (sbv/cbv).atan()
    p = arb(1)/2 - cav; A = cbv - kb*(sbv - sav)
    x = (1 - R_*hv - dv*(C2v - kb*S2v))/2; w = c_ - r_*hv - 2*x; X = x + dv*C2v; H = hv - dv*S2v; D = X + x + w
    m = -(2*X + kb*H)*cav + kb*D*sav; n = (D + kb*H)*cbv - (kb*D - H)*sbv
    return dict(t=t, s=s_, c=c_, r=r_, R=R_, h=hv, d=dv, x=x, w=w, X=X, H=H, D=D, m=m, n=n, a=a, b=b, p=p, A=A,
                ca=cav, sa=sav, cb=cbv, sb=sbv, C2=C2v, S2=S2v,
                L=2*(x + dv + m + s_*(b - a) + n), W=2*(p + c_*A + s_*(b - a)),
                acute=bool(cav > 0 and sav > 0 and cbv > 0 and sbv > 0))
if __name__ == '__main__':
    for kf in ['0.46822', '0.48', '0.49', '0.4964', '0.49649901104']:
        z = point(kf); kb = arb(kf); q = derived(kb, [arb(mp.nstr(v, 48)) for v in z])
        print(kf, 'd', q['d'].str(6), 'h', q['h'].str(8), 'E', q['L'].str(12), 'L-W', (q['L'] - q['W']).str(3),
              'p+A-2s^2', (q['p'] + q['A'] - 2*q['s']**2).str(3), 'a', q['a'].str(5), 'b', q['b'].str(5),
              'pi/2-t', (arb.pi()/2 - q['t']).str(5))
        kb2, K = krawczyk(mpf(kf), mpf(kf) + mpf('1e-4')); print('   krawczyk', K is not None)
    from rt2b_cons import solve, quantities
    q = quantities(mpf('0.49649901104'), solve(mpf('0.49649901104'))); print('main at k_s: E', mp.nstr(q['L'], 15), 'p+A-2s^2', mp.nstr(q['p'] + q['A'] - 2*q['s']**2, 3))
