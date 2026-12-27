"""Two derivatives for the four equal radii. Work modulo z^2-z+1."""
import sympy as S
x,y,z=S.symbols('x y z')
G=z**3/((x-z)*(y*z-1)**3)
A=S.factor(S.diff(G,z)/(2*G))
B=S.factor(S.diff(A,z)+A**2)
def rem(F):
    return S.rem(F,z*z-z+1,z)
def condition(F,sign):
    n,d=map(rem,S.fraction(S.factor(F)))
    v=rem(n*d.subs(z,1-z)+sign*n.subs(z,1-z)*d)
    return S.cancel(v/(2*z-1) if sign==-1 else v)
f,g=condition(G*A*A,-1),condition(B/A,1)
gc=g.subs({x:y,y:x},simultaneous=True)
r=S.gcd(S.resultant(g,gc,y),S.resultant(f,g,y))
print(S.factor(r))
assert S.Poly(r,x).monic()==S.Poly(x*(x**2-x+1)**5,x).monic()
