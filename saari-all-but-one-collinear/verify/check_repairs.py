"""Checks of the formulas added after the first independent read. Each group has a planted error that must fail."""
import sympy as sp
t,ag,ah,ak,F1,G0,G1,e1,la=sp.symbols('t a_g a_h a_k F1 G0 G1 e1 l')
F=F1*t; G=G0+G1*t; Qo=G*ag-e1*t   # case (F), F(tau_g)=0 and e_g=G a_g-Q_o=e1 t
def poly_log(sign=1):
    A,B=F1*ag,e1                   # log coefficients of p_g*, q_g* up to one common factor
    return sp.expand(A*G*(ak-ah)-sign*B*F*(ak-ah)-(ak-ah)*F1*Qo)
assert poly_log()==0 and poly_log(-1)!=0
p,x,y=sp.symbols('p x y',positive=True)
f=(x*p)/((x*p)*(y*p))**sp.Rational(3,2); g=x**-sp.Rational(1,2)*y**-sp.Rational(3,2)
assert sp.simplify(f*p**2/g)==1 and sp.simplify(f*p**3/g)!=1
Gs=sp.symbols('Gs'); assert sp.expand(Gs*ah-Gs*ag-Gs*(ah-ag))==0 and sp.expand(Gs*ah-Gs*ag-Gs*(ah+ag))!=0
h=2*la/3; N=3+2*la                 # Lemma (affine): 3 h_a = 2 l
assert sp.simplify(N-3*(h+1))==0 and sp.simplify(N-1-3*(h+1))!=0
assert sp.simplify(N+2*h+2-3*(h+1)-(2*h+2))==0
assert sp.simplify(N-(2*h+2)-(h+1))==0   # positive since h>=0
print('repair formulas: 6 checks passed, 4 planted errors rejected')
