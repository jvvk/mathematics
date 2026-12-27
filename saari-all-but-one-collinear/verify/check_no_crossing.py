#!/usr/bin/env python3
"""Exact checks of the formulas in Sections 6 to 9 of the paper (the case without a crossing).

Each check recomputes one displayed formula symbolically (SymPy). It does not check the logic of the proof.
With --mutants, one term in each formula is changed and the script confirms that the check then fails."""
import sys
from sympy import (Function, Rational as Q, Symbol, cancel, diff, expand, series, simplify, symbols, together)

def checks(m):
    """m = index of the planted error (0 = none)."""
    e = lambda k: 1 if m == k else 0
    t, u, j, g, c, be = symbols('t u j g c beta')
    D = lambda f: diff(f, u) * (-be * u)
    out = []
    add = lambda name, expr: out.append((name, expr))
    # Section 7.2
    for J in (1, 2, 3):
        rz = 2*be*(1 + g*u**J); rw = -2*be*(1 + (g + J*c)*u**J)
        add(f'7.2 divided acceleration in Z, j={J}', expand(rz**2 + D(rz)).coeff(u, J) - (2+e(1))*(4-J)*g*be**2)
        add(f'7.2 divided acceleration in W, j={J}', expand(rw**2 + D(rw)).coeff(u, J) - 2*(4+J+e(2))*(g+J*c)*be**2)
    d = 2*(4+j)*(g+j*c) - 2*(4-j)*g
    add('7.2 difference of the two', d.subs(c, -(4-j)*g/6) - (Q(1, 3)+e(3))*g*j*(j-2)*(j+2))
    JP, JG = symbols('J_P J_G')
    add('7.2 coefficient of u in U', g*(-(4+e(4))*be**2*JP - be**2*JG)/2 + be**2*g*JP + be**2*g*(2*JP+JG)/2)
    k, R, mo, ma, s, mi, eta = symbols('kappa R m_o m_a sigma m_i eta')
    JPv = mo*ma*R**2/(mo+ma); kv = ma/mo
    lhs = (1+kv)/R**2*(-s*mi + mi/(eta*(-kv))*(1+e(5))); rhs = -(ma*s*mi + mo*mi/eta)/JPv
    add('7.2 force of G in W, using eta^2 = -kappa', lhs-rhs)
    # Section 7.3
    x, z, w = symbols('x z w')
    f = series((1-x/z)**Q(-3, 2)*(1-x/w)**Q(-3, 2), x, 0, 3).removeO()
    add('7.3 second divided difference', f.coeff(x, 2) - Q(15, 8)*(z**-2+w**-2) - (Q(9, 4)+e(6))/(z*w))
    # Section 8: Lemma on Z=W
    a0, a1, b0, b1, C1, C2 = symbols('a0 a1 b0 b1 C1 C2')
    L1 = a0+a1*t; L2 = b0+b1*t; P = L1**4/C1 - (1+e(7))*L2**4/C2; Om = P**Q(-1, 2)
    A = (2*Om*a1+diff(Om, t)*L1)*L1**3/C1; B = (2*Om*b1+diff(Om, t)*L2)*L2**3/C2
    add('8.2 the two expressions for B agree', together(simplify((A-B)*P**Q(3, 2))))
    add('8.2 value of B', together(simplify(A*P**Q(3, 2) - (2+e(8))*L1**3*L2**3*(L1*b1-L2*a1)/(C1*C2))))
    # Section 9
    Rf, Rs, cf = [Function(n)(t) for n in ('R', 'Rs', 'c')]
    dot = lambda h: Rf*Rs*diff(h, t); ze = (diff(Rf, t)*Rs - Rf*diff(Rs, t))/2; l4 = (Rf*Rs)**2
    add('(9.1) p', l4/Rf*diff(Rf*cf, t, 2) - dot(dot(cf)) - (2+e(9))*ze*dot(cf) - l4/Rf*diff(Rf, t, 2)*cf)
    add('(9.1) q', l4/Rs*diff(Rs*cf, t, 2) - dot(dot(cf)) + (2+e(10))*ze*dot(cf) - l4/Rs*diff(Rs, t, 2)*cf)
    di, ei, cd, ad, bd = symbols('d e cdot adot bdot')
    add('(9.4) bracket', di*cd + (ei*(ad-cd)+di*(bd-cd))/2 - (ei*(ad-cd)+di*(cd+bd)*(1+e(11)))/2)
    al, ald, r, v, De, zt = symbols('alpha alphadot r v Delta zeta')
    dd = al-v; vd = r*v - Q(3, 2)*v*dd/di; ddd = ald-vd
    add('(9.10)', 2*dd**2+2*di*ddd - (r*2*di*dd + 2*(ald-r*al)*di + (3+e(12))*al*dd - dd**2))
    add('(9.12)', 2*zt*v**2 + (4*zt/De)*v*((De+di)*dd+di*(v+bd))/2 - ((2+e(13))*zt*al*v + 2*zt/De*(al+bd)*di*v))
    add('(9.11) q part', (De+di)*v - (De*v + (1+e(14))*di*v))
    p0, p1, q0, q1 = symbols('p0 p1 q0 q1'); R0 = p0+p1*t; S0 = q0+q1*t
    dt = lambda h: R0*S0*diff(h, t); z0 = (p1*S0-q1*R0)/2; X = p1*S0; Y = R0*q1
    add('9.3 fastest contact, Q constant', together((dt(dt(R0)) - 2*z0*R0*dt(1/S0)*S0)/R0 - (X**2+(2+e(15))*X*Y-Y**2)))
    p, pd, pdd, bb, bbd, z00 = symbols('phi phid phidd b0_ b0d zeta0')
    add('9.3 equation for the fastest contact', al*(-pdd-2*z00*pd) + 2*z00*al/bb*(bb*pd+p*bbd) + al*(pdd-(2+e(16))*z00*p*bbd/bb))
    S1, mu, ml = symbols('S1 mu m_l'); cb = -S1/ml
    add('9.4 derivative with respect to S1', diff(mu*(ma-cb)*(bb-cb), S1).subs({S1: 0, ma: 0}) - (1+e(17))*mu*bb/ml)
    # exponents
    add('8.1 exponents 28/9 and 10/9', (Q(7, 3)*Q(4, 3)-Q(28, 9)-e(18)) + (Q(2, 3)*Q(5, 3)-Q(10, 9)))
    add('9.4 exponent 2/5', Q(2, 5)-1+Q(3, 2)*Q(2, 5)+e(19))
    return out

def run(m):
    return [n for n, x in checks(m) if simplify(expand(x)) != 0]

if __name__ == '__main__':
    if '--mutants' in sys.argv:
        bad = [m for m in range(1, 20) if not run(m)]
        print(f'planted errors rejected: {19-len(bad)}/19'); sys.exit(bool(bad))
    n = len(checks(0)); bad = run(0)
    for b in bad: print('FAIL', b)
    print(f'{n-len(bad)}/{n} formulas confirmed'); sys.exit(bool(bad))
