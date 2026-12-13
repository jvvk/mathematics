from itertools import combinations, product
from math import comb
from fractions import Fraction as R
import sympy as S
print('SymPy',S.__version__)
def mat(A): return S.Matrix(A)
def rat(a): return R(int(a.p),int(a.q))
def inverse(A):
    return [[rat(v) for v in row] for row in mat(A).inv().tolist()]
def mv(A,w): return [sum(x*y for x,y in zip(row,w)) for row in A]
def det(v,w): return v[0]*w[1]-v[1]*w[0]
forms=[(1,n) for n in range(-4,5)]+[(0,1)]
for pts in combinations(forms,5):
    V=mat([[comb(4,j)*a**(4-j)*b**j for j in range(5)] for a,b in pts])
    assert V.det()==96*S.prod(det(a,b) for a,b in combinations(pts,2))
print('quartics incl. infinity',comb(len(forms),5),'repeated form rank',mat([list(V.row(i)) for i in (0,1,2,3,3)]).rank())
x,y,t,s,q,z,a,b=S.symbols('x y t s q z a b')
L=S.sqrt(x*y)
assert S.simplify(-(a*L.diff(x)+L.diff(y)).diff(x)*b-(a*L.diff(x)+L.diff(y)).diff(y)-L*(a*y-x)*(b*y-x)/(4*x*x*y*y))==0
assert S.cancel(s*(1/t-t/s)+t-s/t)==0
print('cross derivative and momentum OK')
# Implicit second jet from f(Y)=(q+e)Y+h-e*z. Use only s, f'', f''', w, w', w''.
F,G,w,W,H=S.symbols('F G w W H')
Y1=(y-z)/(s-q)
Y2=(2*Y1-F*Y1**2)/(s-q)
D=1-q/s
D1=-1/s+q*F*Y1/s**2
D2=2*F*Y1/s**2+q*((G*Y1**2+F*Y2)/s**2-2*F**2*Y1**2/s**3)
P=(H*Y1**2+W*Y2)*D+2*W*Y1*D1+w*D2
assert S.cancel(P.subs(z,y))==0
assert S.cancel(S.diff(P,z).subs(z,y)+2*F*w/(s*(q-s)**2))==0
print('pencil quotient at z=y',S.factor(S.diff(P,z).subs(z,y)))
for f,g in [(y**2,y+1),(y**3-y,S.Integer(1)),(1/y,y**2),(2*y+1,2*y+1),(y**4+2*y,(y-2)**3)]:
    print('pencil',f,g,S.factor(P.subs({s:f.diff(y),F:f.diff(y,2),G:f.diff(y,3),w:g,W:g.diff(y),H:g.diff(y,2)}).subs({y:2,q:3})))
# P as a rational function of q. Check identically zero with normalized nonzero w and nonlinear f''.
pnum=S.together(P.subs(w,1)).as_numer_denom()[0]
gb=S.groebner(S.Poly(pnum,z,q).coeffs()+[a*s*F-1],a,s,F,G,W,H,y)
assert list(gb)==[1]
print('zero pencil ideal w=1, s*f2 nonzero',list(gb))
# Vary the point of expansion on a transcendental graph f=c*exp(y).
# Moving initial data (y0,x0), slope x0. Include tangent vectors to its flow.
cnt=0
X,dX,dY=S.symbols('X dX dY')
# Center the two flows at (0,X), fixing the evaluation variable when taking the variation.
fx=(X+t*dX)*S.exp(y-t*dY)
gy=t*dY+S.log(x/(X+t*dX))
dw=fx.diff(t).subs(t,0)
du=gy.diff(t).subs(t,0)
rows=[[g.diff(y,k).subs(y,0) for g in (1+0*y,fx.subs(t,0),dw)] for k in range(6)]
assert mat(rows).rank()==2
for x0,dy,dx in product([R(1),R(-2),R(1,3)],range(-3,4),range(-3,4)):
    subs={X:x0,dX:dx,dY:dy}
    u=R(dx)-x0*dy
    assert du.subs(subs)==-u/x0
    assert all(row[2].subs(subs)==u for row in rows)
    cnt+=1
print('moving initial jets',cnt,'Taylor rank',mat(rows).rank())
# Rational map with two totally ramified points over 1,-1 and simple poles.
# Test both weights for simple and higher poles, including infinity.
for n in range(1,9):
    f=(1+z**n)/(1-z**n)
    for m in range(1,6):
        # dx/(x^2-1)^m, poles +/-1, regular infinity
        pull=S.factor(f.diff(z)/(f**2-1)**m)
        assert S.cancel(pull - 2*n*(1-z**n)**(2*m-2)/(4**m*z**(1+n*(m-1))))==0
        def val(g):
            A,B=S.cancel(g).as_numer_denom()
            return min(k[0] for k,c in S.Poly(A,z).terms())-min(k[0] for k,c in S.Poly(B,z).terms())
        out=[pull,-pull.subs(z,1/z)/z**2]
        assert all(val(h)==-1-n*(m-1) for h in out)
        if m==1: assert sum(abs(S.limit(h*z,z,0)) for h in out)==n
print('ramified two-pole tests',8*5)
for i,j in product(range(1,13),repeat=2):
    # slope fields include sqrt(y); use common parameter u=exp(sqrt(y)).
    def weight(r):
        total=0
        for k in [3,-3]:
            g=2*S.Integer(k)/(r*x)
            assert S.cancel(g.subs(x,z**r)*r*z**(r-1)-2*k/z)==0
            total+=abs(S.limit(x*g,x,0))+abs(S.limit(-g.subs(x,1/z)/z,z,0))
        return total
    assert weight(j)/weight(i)==S.Rational(i,j)
print('disconnected fiber ratios',12**2)
u=S.symbols('u')
assert S.expand((1+u)**2-u**4+(u**2-u-1)*(u**2+u+1))==0
print('cycle',S.factor((1+u)**2-u**4))
rates=set(R(a,b) for a,b in product(range(1,41),repeat=2))
sols=[v for v in rates if 1/v==(v/(1+v))*(v*v/(1+v))]
assert sols==[]
print('rational u tested',len(rates),'solutions',sols)
# identity in R1 (9), local degrees on punctured g-line:
p=S.symbols('p')
h=1-p**2/(1-z)
logder=(1+1/p)/z+1/(1-z)
assert S.cancel(logder.subs(z,1+p))==0 and S.cancel(h.subs(z,1+p)-(1+p))==0
print('R1 critical derivative',S.factor(logder.diff(z).subs(z,1+p)),'involution derivative',S.cancel(h.diff(z).subs(z,1+p)))
# Two genuine places over y=infinity. t and 1-t have the same y.
# A(t)=t(t-1)^2 exp(t), B(t)=A(t)^3. Relative slope (dA/dy)/A.
A=t*(t-1)**2*S.exp(t)
B=A**3
Y=1/(t*(t-1))
assert S.cancel(Y.subs(t,1-t)-Y)==0
assert S.cancel(A.diff(t)/(A*Y.diff(t))).is_rational_function(t)
def rate(f,r):
    return S.limit((t-r)*f.diff(t)/f,t,r)
print('two-place rates',[[rate(f,r) for r in (0,1)] for f in (A,B)])
for a0 in [t,1-t]:
    for b0 in [t,1-t]:
        U=A.subs(t,a0); V=B.subs(t,b0)
        k=rate(U,0)/rate(V,0)
        print(a0,b0,'ratio',k,'log derivative error',S.factor(U.diff(t)/U-k*V.diff(t)/V))
# Direct fourth-order chain rule with formal multivariable L represented by symmetric rank-one terms.
# For one summand g(phi(y)), where phi is linear, specialize only after differentiating.
v,c,d,e=S.symbols('v c d e')
g=S.Function('g')
arg=v*t+c*t**2/2+d*t**3/6+e*t**4/24
expected=sum(co*g(x).diff(x,i).subs(x,0) for i,co in enumerate([0,e,4*v*d+3*c**2,6*v*v*c,v**4]) if co!=0)
assert S.simplify(g(arg).diff(t,4).subs(t,0)-expected)==0
print('fourth derivative coefficients OK')
