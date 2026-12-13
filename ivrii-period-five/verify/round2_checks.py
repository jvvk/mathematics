"""Small symbolic tests for the arguments in the paper. No floating point."""
from itertools import combinations
import sympy as S
from math import comb
print("SymPy", S.__version__)
for degree in range(2,6):
    M = S.Matrix([[comb(degree,k)*p**k for p in range(5)] for k in range(degree+1)])
    print("5 binary powers, degree",degree,"rank",M.rank(),"nullity",len(M.nullspace()))
for pts in combinations(range(-4,5),5):
    M=S.Matrix([[comb(4,k)*p**k for p in pts] for k in range(5)])
    assert M.det()==96*S.prod(b-a for a,b in combinations(pts,2))
print("quartic Vandermonde determinants:",comb(9,5),"passed")
q,h,t,s,x,y,z=S.symbols('q h t s x y z')
p=lambda t:S.Matrix([1/t,t])/2
assert S.simplify((p(t)-p(s/t)).dot(S.Matrix([s,1])))==0
print("signed reflection momentum difference kills tangent")
# Moving third mirror x=f(y), displacement w(y).
# On line x=q y + h, partials of y are y/(f'-q), 1/(f'-q).
for f,w in [(y**2,y+1),(y**3-y,1),(1/y,y**2),(2*y+1,2*y+1)]:
    V=w*(1-q/f.diff(y))
    def pencil(F):
        return S.factor(F.diff(q)+(y-z)/(f.diff(y)-q)*F.diff(y))
    P=pencil(pencil(V))
    assert S.simplify(P.subs(z,y))==0
    print('mirror',f,'motion',w,'pencil polynomial at q=3, y=2:',S.factor(P.subs({q:3,y:2})))
# Pullback weights of a pole of order m under z -> z^e
for m in range(-3,8):
    for e in range(1,9):
        n=e*m-(e-1)
        assert max(n-1,0)==e*max(m-1,0)
        if m==1: assert S.residue(e*z**(e-1)/(z**e),z,0)==e
print('pole and residue pullbacks: 88 passed')
u=S.symbols('u')
for U in [S.Rational(1,2),1,2,3,4]:
    U=S.Rational(U)
    power=2+1/U
    p0=U/(1+U)
    g=z
    j=1-p0**2/(1-z)
    def degree(F):
        num,den=S.cancel(F).as_numer_denom()
        return max(S.degree(num,z),S.degree(den,z))
    ds=[degree(v**power.p/(1-v)**power.q) for v in [g,j]]
    print("round 1 (9), u =",U,"degrees after clearing powers",ds)
    assert ds[0]==ds[1]
cycle=S.factor(S.together((1/u)/(u**2/(1+u))-u/(1+u)).as_numer_denom()[0])
assert S.expand(cycle+(u**2-u-1)*(u**2+u+1))==0 and not S.polys.polytools.ground_roots(cycle)
print("cycle numerator",cycle,"rational roots",S.polys.polytools.ground_roots(cycle))
# A disconnected fiber example for Section 7, not a billiard.
# x_n=exp(n sqrt(y)), slope = n x_n/(2 sqrt(y)).
# At y=9 the two components have sqrt(y)=+3 and -3.
# Pull back dx_n/slope under x_n=z^n. Compute W from 0 and infinity.
for n in range(1,6):
    W=0
    for root in [3,-3]:
        F=2*root/(n*x)
        W+=abs(S.residue(F,x,0))+abs(S.residue(-F.subs(x,1/z)/z**2,z,0))
        assert S.cancel(F.subs(x,z**n)*n*z**(n-1)-2*root/z)==0
    assert n*W==24
    print('two-component fiber n =',n,'W =',W,'pullback weight =',n*W)
# Direct Hessian of a single edge on the chosen square root sheet.
a,b=S.symbols('a b')
L=S.sqrt(x*y)
H=S.hessian(L,(x,y))
assert (H*S.Matrix([x,y])).applyfunc(S.simplify)==S.zeros(2,1)
cross=-(S.Matrix([a,1]).dot(H*S.Matrix([b,1])))
assert S.simplify(cross-L*(a*y-x)*(b*y-x)/(4*x**2*y**2))==0
print('edge cross derivative = L (a y - x) (b y - x) / (4 x^2 y^2)')
