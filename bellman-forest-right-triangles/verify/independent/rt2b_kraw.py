"""Claude: Krawczyk enclosure of the RT2-both main construction (both.md (1)) on k-boxes.
Unknowns h, ca, sa, cb, sb, m, n; equations: unit circle twice, the two vector identities, residual (1)."""
import sympy as sp, numpy as np
import exactlam  # noqa: F401  exact Arb constants in lambdify (referee finding 7)
from flint import arb, arb_mat, ctx
from mpmath import mp, mpf, findroot
from rt2b_cons import solve, quantities
ctx.prec = 160; mp.dps = 40
kS = sp.symbols('k')
Z = h, ca, sa, cb, sb, m, n = sp.symbols('h ca sa cb sb m n')
r = 1/kS; R = r + kS; s = kS/sp.sqrt(1+kS**2); c = 1/sp.sqrt(1+kS**2)
x = (1 - R*h)/2; w = c - 1 + kS*h; D = 2*x + w
F = [ca**2 + sa**2 - 1, cb**2 + sb**2 - 1,
     (1 - r*h) - (s*sa - m*ca), (s - h) - (s*ca + m*sa),
     (D + kS*h) - (s*sb + n*cb), (s - 2*h) - (s*cb - n*sb),
     R*(sp.Rational(1, 2) - ca) + r*(cb - kS*(sb - sa)) + kS*(ca - cb) - sb]
N = len(Z)
Jac = sp.Matrix(F).jacobian(Z)
sq = {'sqrt': lambda v: arb(v).sqrt() if not isinstance(v, arb) else v.sqrt()}
fF = sp.lambdify((kS,) + Z, F, modules=[sq]); fFk = sp.lambdify((kS,) + Z, [sp.diff(f, kS) for f in F], modules=[sq]); fJl = sp.lambdify((kS,) + Z, Jac.tolist(), modules=[sq])
A_ = lambda v: v if isinstance(v, arb) else arb(v)
def point(kf):
    q = quantities(mpf(kf), solve(kf))
    return [solve(kf), mp.cos(q['a']), mp.sin(q['a']), mp.cos(q['b']), mp.sin(q['b']), q['m'], q['n']]
def krawczyk(k0, k1):
    km = (mpf(k0) + mpf(k1))/2; z0 = point(km)
    kb = arb(str(km), str((mpf(k1) - mpf(k0))/2*(1 + mpf('1e-20'))))
    z0a = [arb(mp.nstr(v, 45)) for v in z0]
    Jm = fJl(arb(str(km)), *z0a)
    Mf = np.linalg.inv(np.array([[float(A_(Jm[i][j]).mid()) for j in range(N)] for i in range(N)]))
    M = arb_mat([[arb(float(Mf[i, j])) for j in range(N)] for i in range(N)])
    # mean-value form in k: F(k, z0) in F(km, z0) + F_k(kb, z0) (kb - km)
    dk = kb - arb(str(km))
    MF0 = M*arb_mat([[A_(v)] for v in fF(arb(str(km)), *z0a)])
    MFk = M*arb_mat([[A_(v)] for v in fFk(kb, *z0a)])      # keep dk outside the product (one shared interval)
    MF = arb_mat([[MF0[i, 0] + MFk[i, 0]*dk] for i in range(N)])
    for rr in (1e-14, 1e-12, 1e-10, 1e-8, 1e-6, 1e-5, 3e-5, 1e-4, 3e-4, 1e-3):
        rad = arb(0, rr); Zb = [z0a[i] + rad for i in range(N)]
        JZ = arb_mat([[A_(v) for v in row] for row in fJl(kb, *Zb)])
        Cm = arb_mat([[arb(int(i == j)) for j in range(N)] for i in range(N)]) - M*JZ
        K = [z0a[i] - MF[i, 0] + sum((Cm[i, j]*rad for j in range(N)), arb(0)) for i in range(N)]
        if all((K[i] - z0a[i]).abs_upper() < rr for i in range(N)):
            return kb, K
    return kb, None
def derived(kb, K):
    """all quantities of both.md from the enclosed unknowns (a, b acute: checked by ca, sa, cb, sb > 0)."""
    hv, cav, sav, cbv, sbv, mv, nv = K
    t = kb.atan(); s_ = t.sin(); c_ = t.cos(); r_ = 1/kb; R_ = r_ + kb
    a = (sav/cav).atan(); b = (sbv/cbv).atan()
    p = arb(1)/2 - cav; A = cbv - kb*(sbv - sav)
    xv = (1 - R_*hv)/2; wv = c_ - 1 + kb*hv
    return dict(t=t, s=s_, c=c_, r=r_, R=R_, h=hv, x=xv, w=wv, D=2*xv + wv, m=mv, n=nv, a=a, b=b, p=p, A=A,
                ca=cav, sa=sav, cb=cbv, sb=sbv,
                L=2*(xv + mv + s_*(b - a) + nv), W=2*(p + c_*A + s_*(b - a)),
                acute=bool(cav > 0 and sav > 0 and cbv > 0 and sbv > 0))
if __name__ == '__main__':
    for k0 in ['0.497', '0.55', '0.6', '0.626']:
        kb, K = krawczyk(mpf(k0), mpf(k0) + mpf('0.0001'))
        q = derived(kb, K)
        print(k0, 'h', q['h'].str(8), 'W', q['W'].str(10), 'L-W', (q['L'] - q['W']).str(3), 'rad a', q['a'].rad(), q['acute'])
