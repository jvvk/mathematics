import os
HERE=os.path.dirname(os.path.abspath(__file__))
import sympy as s, pickle
x,y,t,l,z=s.symbols('x y t l z')
d=pickle.load(open(os.path.join(HERE,'chain.pkl'),'rb'))
J,L,G,R0=d['J'],d['L'],d['G'],d['R0']
c,fl=s.factor_list(R0)
polys=[f for f,e in fl if s.degree(f,y)>=5]
for f in polys:
    sh=s.Poly(s.expand(f.subs(y,z+s.Rational(1,2))),z); print('deg',s.degree(f,y),'shifted coeffs',sh.all_coeffs())
qd=4*y**2-2*y-1; r5=s.sqrt(5); y0=(1+r5)/4
def back(e): # expression in sqrt5 -> polynomial in y using sqrt5 = 4y-1
    return s.expand(s.expand(e).subs(r5,4*y-1))
PJ=s.Poly(s.expand(J.subs(y,y0)),t,extension=r5); PL=s.Poly(s.expand(L.subs(y,y0)),t,extension=r5)
a,b,g=PJ.gcdex(PL); print('gcd at golden y:',g)
a=back(a.as_expr()); b=back(b.as_expr()); gg=back(g.as_expr())
lhs=s.expand(a*J+b*L-gg)
gam,rem=s.div(lhs,qd,y); print('remainder mod quadratic (must be 0):',s.simplify(rem))
if s.simplify(rem)!=0: raise SystemExit('gcd certificate fails')
print('gcd poly in y,t:',gg)
# x step
Gp=s.Poly(G,x); g1,g0=Gp.coeff_monomial(x),Gp.coeff_monomial(1)
sub=lambda e: s.rem(s.expand(e.subs(t,y-s.Rational(1,2))),qd,y)
g1r=sub(g1); g0r=sub(g0); print('g1 reduced',g1r,' g0 reduced',g0r)
conj=g1r.subs(y,s.Rational(1,2)-y); nrm=s.rem(s.expand(g1r*conj),qd,y); print('norm g1 (must be nonzero rational):',nrm)
if not (nrm.is_number and nrm!=0): raise SystemExit('g1 may vanish')
X0=s.radsimp(-g0r.subs(y,y0)/g1r.subs(y,y0)); print('x =',X0)
# h-k numerator: (5+t)(1+y^2 x)-6y^2(1+x), linear in x
Nhk=s.expand((5+t)*(1+y*y*x)-6*y*y*(1+x)); n1=s.Poly(Nhk,x).coeff_monomial(x); n0=s.Poly(Nhk,x).coeff_monomial(1)
print('g1*Nhk reduced (must be 0):',sub(s.expand(-n1*g0+g1*n0)))
if sub(s.expand(-n1*g0+g1*n0))!=0: raise SystemExit('h=k certificate fails')
# m-n with h=k: m-n = h/x-1-t-2y+k/(xy) ; multiply by x y (1+x)(1+y^2x): use h formula
h=(5+t)*x/(1+x); k=6*y*y*x/(1+y*y*x)
Nmn=s.factor(s.together(h/x-1-t-2*y+k/(x*y)))
print('m-n =',Nmn)
pickle.dump(dict(a=a,b=b,gg=gg,gam=gam,g1=g1,g0=g0),open(os.path.join(HERE,'tail.pkl'),'wb'))
