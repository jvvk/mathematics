"""V1: P,Q annihilate G (exact, coefficientwise). V2: each curve passes through Sun's point (exact).
Independent of Codex code."""
from fractions import Fraction as Fr
from math import factorial as fa
import sympy as S
def a(j,l):
    if j<0 or l<0: return Fr(0)
    n=j+l
    half=Fr(1)
    for i in range(n): half*=Fr(2*i+1,2)
    return Fr(fa(j+3*l),fa(j)*fa(l)**3)*half/fa(n)
# P = m(m+k) - u(m+k+1/2)(m+3k+1): coefficient of u^j v^l of P G
def PG(j,l): return j*(j+l)*a(j,l) - (j-1+l+Fr(1,2))*(j-1+3*l+1)*a(j-1,l)
# Q = 2u^2 k(k+m+1/2) + 2u k(2k-m) - 12 v m(m+3k+1)
def QG(j,l): return (2*l*(l+j-2+Fr(1,2))*a(j-2,l) + 2*l*(2*l-(j-1))*a(j-1,l)
                    - 12*j*(j+3*(l-1)+1)*a(j,l-1))
bad=[(j,l) for j in range(40) for l in range(40) if PG(j,l)!=0 or QG(j,l)!=0]
print('V1 P,Q nonzero coefficients (j,l<40):', bad[:5], 'count', len(bad))
z=S.symbols('z')
cases={
 1:dict(U=-z*(3*z-4)*(z**2+4*z-8)**2/(2*(z+2)*(z**2-8*z+8)**2), V=z**4*(z**2+2*z-4)**3/(8*(z+2)**3*(z**2-8*z+8)**2),
        z0=3*z**2+8*z-8, iv=(S.Rational(3,4),S.Rational(4,5)), x=-324, t=S.Rational(-1,1728)),
 2:dict(U=z*(5*z**2-8*z+4)/(3*z-2)**2, V=z**2*(z-1)**3/(3*z-2)**2,
        z0=10*z**3-25*z**2+20*z-4, iv=(S.Rational(29,100),S.Rational(3,10)), x=-20, t=S.Rational(-1,160)),
 3:dict(U=4*z*(1-3*z)/(1-4*z), V=4*z**4/(1-4*z), z0=6*z+1, iv=(-1,0), x=-324, t=S.Rational(1,2160)),
 4:dict(U=4*z*(1-3*z)/(1-4*z), V=4*z**4/(1-4*z), z0=9*z-1, iv=(0,1), x=486, t=S.Rational(1,3645)),
}
for c,d in cases.items():
    roots=[r for r in S.Poly(d['z0'],z).real_roots() if d['iv'][0]<r<d['iv'][1]]
    assert len(roots)==1, (c,roots)
    r=roots[0]
    xval=S.nsimplify(S.simplify((d['U']/d['V']).subs(z,r))); tval=S.simplify((d['V']/4).subs(z,r))
    print('V2 case',c,'root',r,' x=',S.simplify(xval-d['x'])==0,' t=',S.simplify(tval-d['t'])==0, xval, tval)
