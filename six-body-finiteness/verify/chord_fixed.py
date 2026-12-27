"""Corrected certificate for the five-participant step (Section 34), k = 1, 2, 3.
k labels of mass 1 (partner mass b), 5-k of mass b (partner mass 1), sixth mass m.
Inertia of the five, times (1+b)^(4/3): J = b(k b + 5 - k).  b=(1+4s)/(1+s), m=4t/(1+t)."""
import sys, sympy as sp
from sympy import Poly
s, t = sp.symbols('s t')
def polys(k, d):
    l, B, u, C = Poly(1+s, s, t), Poly(1+4*s, s, t), Poly(1+t, s, t), Poly(4*t, s, t)
    L = k*l + (5-k)*B
    E = (k*(k-1)//2)*l*l + k*(5-k)*l*B + ((5-k)*(4-k)//2)*B*B
    Jn = B*(k*B + (5-k)*l)
    A = 2*d**3*(l+B)*u + L*u + l*C
    D = (3*d**2*(l+B)**2*(E*u + C*l*L) - l*Jn*A)*u
    F = C*l*A
    Y = D - B*B*F
    H = (l+B)**2*((L*u - 2*C*l)*D + L*u*B*B*F)
    return D, F, Y, D*Y**4*u**2 - F**3*H**2
def direct(k, d, b, m):
    S = k+(5-k)*b; P = sp.Rational(k*(k-1), 2)+k*(5-k)*b+sp.Rational((5-k)*(4-k), 2)*b*b+m*S
    W = ((1+b)*P*3*d**2/(2*d**3+(S+m)/(1+b)) - b*(k*b+5-k))/m
    return W, W*(W-b*b)**4 - (1+b)**4*((S-2*m)*W+S*b*b)**2
for k in range(1, 4):
    for d in (sp.Rational(4, 3), sp.Rational(7,5), sp.Rational(13, 10)):
        D, F, Y, X = polys(k, d)
        # tie the polynomials to the formulas at an exact point
        s0, t0 = sp.Rational(3, 7), sp.Rational(5, 11)
        b0, m0 = (1+4*s0)/(1+s0), 4*t0/(1+t0)
        W, G = direct(k, d, b0, m0)
        l0,u0 = 1+s0,1+t0
        assert W == D.eval((s0, t0))/(l0**2*F.eval((s0, t0)))
        assert G == X.eval((s0, t0))/(l0**10*u0**2*F.eval((s0, t0))**5)
        for poly, deg in ((Y, (4, 2)), (X, (20, 12))):
            assert poly.degree_list() == deg and len(poly.coeffs()) == (deg[0]+1)*(deg[1]+1) and min(poly.coeffs()) > 0
        print(k, d, [(p.degree_list(), len(p.coeffs()), min(p.coeffs()) > 0, float(min(p.coeffs()))) for p in (Y, X)], flush=True)
print('ok')
