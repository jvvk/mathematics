import sympy as S
a,b,u,t=S.symbols('a b u t')
T=1+2*a
p=u**3+u**2+(1+a)*u+1+a+b
g=b*b+2*a*b+2*a+2*a*a
r=S.factor(S.resultant(g,S.discriminant(p,u),b))
print(r)
assert S.expand(r-4*(a+1)**2*(4*a**4-40*a**3+97*a**2+176*a+64))==0
q=S.expand(125*(t+2)**3*(t+1)**4-(t+5)*(5*t*t+t)**3)
print(q)
assert min(S.Poly(q,t).all_coeffs())>0
V=S.Matrix([[0,0,-1-a-b],[1,0,-1-a],[0,1,-1]])
X=V**2
I=S.eye(3)
N=X*(X*X-T*I)**2
D=(X-T*I)**3*(I-X)**3
l=S.symbols('l')
def reduce(v):
    return S.rem(v,g,b)
res=S.Poly(S.expand((D+l*N).det()),l)
d0,d1,d2=[reduce(res.nth(i)) for i in range(3)]
E=reduce(d1*d1-4*d0*d2)
print(S.factor(E.coeff(b)))
c=S.factor(S.gcd(E.coeff(b), E.subs(b,0)))
print(c)
assert S.Poly(E.coeff(b),a).degree()==26 and S.expand(c-16*a**2)==0
print('ok')
