# WARNING: exploratory record, not a check. The values of g and alpha*h + beta*g that v6_numeric.py prints for
# cases 1 and 2 are INVALID: v6_numeric.py sums the double series over a box of indices, which does not converge
# at those points. v6b_cases12.py, which sums by total degree, replaces those lines; see README.md. v6_numeric.py
# does not exit nonzero on a mismatch. It tests the transformation laws at two fixed points and identity (C) at the
# endpoint z0 only, whatever the docstring below says.
"""V6/V7: independent numerics. For each case: tau0 fixed by T; R(T tau)=R(tau/n-type) at random tau;
R(tau0) = X(z0); identity (C) g(z) = m0 DR/(w LX) at several z on the segment; final value
alpha*h+beta*g = Sun's RHS via K formula and directly; segment conditions."""
from mpmath import mp, mpf, mpc, sqrt, pi, exp, qp, diff, findroot, cbrt, polyroots, log, fabs, im, re
from math import comb, factorial as fa
mp.dps=40
def eta(t): return exp(2j*pi*t/24)*qp(exp(2j*pi*t))
def E30(t): return eta(3*t)*eta(5*t)*eta(6*t)*eta(10*t)/(eta(t)*eta(2*t)*eta(15*t)*eta(30*t))
def E10(t): return (eta(t)*eta(2*t)/(eta(5*t)*eta(10*t)))**2
R={30:lambda t: 2+E30(t)+1/E30(t), 10:lambda t: 6+E10(t)+25/E10(t)}
def DR(M,t): return diff(lambda s: R[M](s), t)/(2j*pi)
cases={
 1:dict(M=30,tau=1j/sqrt(6),T=lambda t:-1/(6*t),RT=lambda t:R[30](t/5),
        U=lambda z:-z*(3*z-4)*(z**2+4*z-8)**2/(2*(z+2)*(z**2-8*z+8)**2), V=lambda z:z**4*(z**2+2*z-4)**3/(8*(z+2)**3*(z**2-8*z+8)**2),
        X=lambda z:(4/z-1)**2-1, w2=lambda z:-(z**2+2*z-4)**2*(3*z-4)*(z+4)*(z-1)*(z-2)/(4*(z+2)*(z**2-8*z+8)**2), m0=2,
        z0=(-4+2*sqrt(10))/3, ab=(6,1), rhs=24/(25*pi)*sqrt(375+120*sqrt(10))),
 2:dict(M=10,tau=1j/sqrt(2),T=lambda t:-1/(2*t),RT=lambda t:R[10](t/5),
        U=lambda z:z*(5*z**2-8*z+4)/(3*z-2)**2, V=lambda z:z**2*(z-1)**3/(3*z-2)**2, X=lambda z:16*(1/z-1)**2,
        w2=lambda z:(1-z)**2*(1-2*z)*(5*z**2-8*z+4)/(2-3*z)**2, m0=2,
        z0=[r for r in polyroots([10,-25,20,-4]) if fabs(im(r))<1e-30 and 0.29<re(r)<0.3][0].real, ab=(4,1),
        rhs=sqrt(30)/(5*pi)*(5+cbrt(145+30*sqrt(6)))/(145+30*sqrt(6))**(mpf(1)/6)),
 3:dict(M=30,tau=mpf(1)/2+1j*sqrt(mpf(7)/60),T=lambda t:(15*t-11)/(30*t-15),RT=lambda t:R[30]((t-4)/7),
        U=lambda z:4*z*(1-3*z)/(1-4*z), V=lambda z:4*z**4/(1-4*z), X=lambda z:1/z, w2=lambda z:(1+z)*(1-3*z)*(1-8*z), m0=1,
        z0=-mpf(1)/6, ab=(357,103), rhs=90/pi),
 4:dict(M=30,tau=1j/sqrt(15),T=lambda t:-1/(15*t),RT=lambda t:R[30](t/2),
        U=lambda z:4*z*(1-3*z)/(1-4*z), V=lambda z:4*z**4/(1-4*z), X=lambda z:1/z, w2=lambda z:(1+z)*(1-3*z)*(1-8*z), m0=1,
        z0=mpf(1)/9, ab=(1,0), rhs=10/(3*pi)),
}
def coef(m,k): return comb(2*m+2*k,m+k)*comb(m+3*k,m)*fa(3*k)//fa(k)**3
def Gval(u,v,weight=False,M=700):
    # G(u,v) = sum a_jl u^j v^l with u=4xt,v=4t  <=> coef(m,k) (u/4)^m (v/4)^k
    s=mpf(0)
    for k in range(M):
        tk=mpf(fa(3*k))/fa(k)**3*(v/4)**k
        if k>8 and fabs(tk)*mpf(16)**k<mpf(10)**(-45): break
        for m in range(M):
            term=coef(m,k)*(u/4)**m*(v/4)**k
            s+= term*((m+k) if weight else 1)
            if m>30 and fabs(term)*(m+k+1)<mpf(10)**(-45): break
    return s
rng=[mpc('0.13','0.71'),mpc('-0.21','0.55')]
for c,d in cases.items():
    M=d['M']; t0=d['tau']
    print('== case',c)
    print('  T(tau0)-tau0 =', mp.nstr(abs(d['T'](t0)-t0),3), '  R(T t)-RT(t) at random t:', [mp.nstr(abs(R[M](d['T'](t))-d['RT'](t)),3) for t in rng])
    r=R[M](t0); print('  R(tau0)=',mp.nstr(r,25),' X(z0)=',mp.nstr(d['X'](d['z0']),25))
    # (C) at points on the segment from 0 to z0: need q(z): solve R(tau)=X(z) along imaginary-ish path; test at z0 only and one interior point
    z0=d['z0']
    g=lambda z: Gval(d['U'](z),d['V'](z))
    gz0=g(z0); w0=sqrt(d['w2'](z0)); LX=z0*diff(d['X'],z0)
    Cval=d['m0']*DR(M,t0)/(w0*LX)
    print('  (C) at z0: g =',mp.nstr(gz0,20),'  m0 DR/(w LX) =',mp.nstr(Cval,20))
    # final: alpha*h + beta*g at z0 equals Sun sum: compute h directly
    h0=Gval(d['U'](z0),d['V'](z0),weight=True)
    a,b=d['ab']; print('  alpha h+beta g =',mp.nstr(a*h0+b*gz0,25),'  Sun RHS =',mp.nstr(d['rhs'],25))
