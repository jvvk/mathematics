"""Exact arithmetic certificate for (d), Python 3 with SymPy."""
import sympy as s
x,y,t,l=s.symbols("x y t l")
h=(5+t)*x/(1+x)
m=h/x-1-t
k=6*y*y*x/(1+y*y*x)
n=-k/(x*y)+2*y
B=s.expand((1-t)*(1+2*t)+(t+y)*(2*t-y+l*(t-2*y)))
p=l-1
q=t+y
D=t*l+y
r=(D-p*m)/h
def num(a):
    return s.cancel(a).as_numer_denom()[0]
P=num(p*n+r*k-D)
T=num(p**2/x+q**2/((1-t)*h)+2*r*D-D**2)
Y=num((l*l*k-h)*(1-t)*h*(D-r)-3*(l*k-h)*q)
A1=(t+y)*k
A2=(t-n)*h+(m-t)*k
Y2=num((A1*(1+l)+A2)*(1-t)*h*(D-r)-3*(A1+A2)*q)
def strip(a):
    if s.expand(a)==0:
        raise SystemExit('zero resultant: elimination step is vacuous')
    out=1
    for f,e in s.factor_list(a)[1]:
        if f not in [x,y,y+1,2*y-1,t-1,t+5,t+y]:
            out*=f**e
    assert out!=0
    return s.expand(out)
def eliminate(a,b,var):
    return strip(s.resultant(a,b,var))
F,G,H,I=[eliminate(a,B,l) for a in [P,T,Y,Y2]]
assert s.degree(G,x)==1
J,K,L=[eliminate(a,G,x) for a in [F,H,I]]
R=s.gcd(eliminate(J,K,t),eliminate(J,L,t))
print('Common univariate factors')
for f,e in s.factor_list(R)[1]:
    roots=s.count_roots(f,s.S.Half,s.oo)
    print(f, 'multiplicity',e,'roots above 1/2',roots)
    if roots:
        assert f in [4*y*y-2*y-1]
for z in [(1+s.sqrt(5))/4]:
    def ev(poly):return s.Poly(poly.subs(y,z),t,extension=True)
    g=s.gcd(s.gcd(ev(J),ev(K)),ev(L)).monic().as_expr()
    print('y =',z,'gcd =',g)
    assert s.simplify(g-(t-z+s.S.Half))==0
    def at(expr):
        return s.simplify(expr.subs({y:z,t:z-s.S.Half}))
    assert at(G.diff(x))!=0
    X=s.radsimp(at(-G.subs(x,0)/G.diff(x)))
    print('x =',X)
    for delta in [k-h,n-m]:
        assert at(delta.subs(x,X))==0
print('Verified: no type (d).')
