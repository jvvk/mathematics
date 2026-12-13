"""Run with python3 -B round2_four_reflective_test.py. All coordinates are in the null chart."""
import sympy as S
from itertools import combinations, permutations, product
from collections import Counter
from math import factorial as fac

print('SymPy', S.__version__)
a,u,X,Y,q,h,z,t = S.symbols('a u X Y q h z t')
R=S.Rational
def zero(x):
    return S.cancel(x)==0
def values(F,A,U):
    return S.cancel(F.subs({a:A,u:U}))
# Independent one-edge differentiation (signed sheet chosen locally)
g=S.sqrt(X*Y)
H0=S.hessian(g,(X,Y))
assert (H0*S.Matrix([X,Y])).applyfunc(S.simplify)==S.zeros(2,1)
assert S.simplify(- (S.Matrix([a,1]).T*H0*S.Matrix([u,1]))[0]
                  -g*(a*Y-X)*(u*Y-X)/(4*X**2*Y**2))==0
print('one-edge Hessian and mixed entry OK')
# Rational normalisation: multiply L by t_AB at the base point, held constant.
def check(name,ys,fs,base):
    A,U=base
    y=[values(v,A,U) for v in ys]
    jets=[[values(f,A,U) for f in row] for row in fs]
    x,s,_,_,f4=zip(*jets)
    I=range(4)
    def delta(v,i): return v[(i+1)%4]-v[i]
    Q=[delta(x,i)/delta(y,i) for i in I]
    assert all(Q[i]*Q[i-1]==s[i]**2 and Q[i] not in (0,s[i],-s[i]) for i in I)
    T=[Q[0]]
    for j in range(1,4): T.append(s[j]*Q[0]/T[-1])
    assert T[-1]==s[0] and all(T[i]**2==Q[0]*Q[i] for i in I)
    ell=[T[i]*delta(y,i) for i in I]
    bv=[Q[0]*(1/T[i-1]-1/T[i])/2 for i in I]
    assert all(bv)
    # Taylor polynomials for the full four-variable length, via binomial series,
    # homogeneous part at a time. Avoid differentiating the orbit equations.
    d=S.symbols('d:4')
    dx=[sum(jets[i][j]*d[i]**j/fac(j) for j in range(5)) for i in I]
    L=[S.Integer(0)]*5
    for i in I:
        P=S.Poly(S.expand(delta(dx,i)*(delta(y,i)+delta(d,i))/(delta(x,i)*delta(y,i))),*d)
        homogeneous=[sum(c*S.prod(v**e for v,e in zip(d,mon)) for mon,c in P.terms()
                         if sum(mon)==j) for j in range(5)]
        r,b,c,e=homogeneous[1:]
        for j,v in enumerate([1,r/2,b/2-r*r/8,c/2-r*b/4+r**3/16,
                        e/2-(2*r*c+b**2)/8+3*r*r*b/16-5*r**4/128]):
            L[j]+=ell[i]*v
    L=[S.expand(v) for v in L]
    assert L[1]==0
    H=S.hessian(L[2],d)
    V=S.Matrix(ys).jacobian([a,u]).applyfunc(lambda v:values(v,A,U))
    assert H.rank()==V.rank()==2 and H*V==S.zeros(4,2)
    p,r=S.symbols('p r')
    v=V*S.Matrix([p,r])
    sub=dict(zip(d,v))
    grad=S.Matrix([2*S.diff(L[3],j).subs(sub) for j in d])
    acc=S.Matrix([0,0,*(-H[2:,2:].inv()*grad[2:,:])]).applyfunc(S.expand)
    actual=S.Matrix([values((p**2*F.diff(a,2)+2*p*r*F.diff(a,u)+r**2*F.diff(u,2)),A,U) for F in ys])
    assert (acc-actual).applyfunc(S.expand)==S.zeros(4,1)
    assert (H*acc+grad).applyfunc(S.expand)==S.zeros(4,1)
    terms=[S.expand(w) for w in [24*L[4].subs(sub),6*grad.dot(acc),3*acc.dot(H*acc)]]
    assert sum(terms)==0
    def coeffs(w):
        return S.Matrix([S.expand(w).coeff(p,4-j).coeff(r,j) for j in range(5)])
    M=S.Matrix.hstack(*(coeffs(bv[i]*v[i]**4) for i in I))
    low=L[4]-sum(bv[i]*f4[i]*d[i]**4/24 for i in I)
    rhs=-coeffs(24*low.subs(sub)+terms[1]+terms[2])
    assert M*S.Matrix(f4)==rhs
    dep=[i+j for (i,j) in combinations('ABCD',2) if
         V[['ABCD'.index(i),'ABCD'.index(j)],:].det()==0]
    print(name,'H nullity',4-H.rank(),'dependent',dep,'quartic rank',M.rank(),
          '4th jet solutions',S.linsolve((M,rhs)))
    if name=='exp+cosh':
        print('  y =',y,'t_AB*L =',L[0], 'v =',list(v))
        print('  fourth terms at (1,2):',[w.subs({p:1,r:2}) for w in terms])
def graph(F,y):return [F.diff(Y,j).subs(Y,y) for j in range(5)]
def symmetric(name,f,A,U):
    s=f.diff(u)
    Q=(f-a)/(u-a)
    c=(f-Q**(-1)*s**2*u)/(1-Q**(-1)*s**2)
    inv=[u]
    for j in range(4):inv.append(inv[-1].diff(u)/s)
    check(name,[a,u,c,f],[graph(Y,a),[f.diff(u,j) for j in range(5)],graph(Y,c),inv],(A,U))
f=S.exp(u)+S.cosh(S.sqrt(2)*u)
symmetric('exp+cosh',f,-2,0)
symmetric('perpendicular',-u,3,1)
def lines(slopes,intercepts,A,U,label):
    Q=(slopes[1]*u+intercepts[1]-slopes[0]*a-intercepts[0])/(u-a)
    ys=[a,u]
    for j in [1,2]:
        Q=slopes[j]**2/Q
        ys.append((slopes[j]*ys[j]+intercepts[j]-Q*ys[j]-intercepts[j+1])/(slopes[j+1]-Q))
    check(label,ys,[graph(m*Y+b,y) for m,b,y in zip(slopes,intercepts,ys)],(A,U))
lines([1,2,6,3],[0]*4,1,3,'concurrent')
lines([1]*4,[0,2,5,3],1,2,'parallel')
circle_Q=Q=(4/u-1/a)/(u-a)
ys=[a,u,-a*u**2*Q/4,-u*a**2*Q]
check('circles',ys,[graph(n/Y,y) for n,y in zip([1,4,1,4],ys)],(1,3))
# f = E+H, E=exp(u), H=cosh(sqrt(2)*u). Parameterise the Zariski
# closure using independent E and L=exp(sqrt(2)*u).
E,L=S.symbols('E L')
D=lambda m:S.expand(E*m.diff(E)+S.sqrt(2)*L*m.diff(L))
F=[E+(L+1/L)/2]
for i in range(4): F.append(D(F[-1]))
assert zero(F[4]-3*F[2]+2*F[0])
assert zero(F[3]-2*F[1]+2*F[0]-F[2])
assert zero(F[1]-(2*F[0]-F[2])-S.sqrt(2)*(L-1/L)/2)
assert S.Matrix([F[0],F[1]]).jacobian([E,L]).det().subs({E:1,L:1})!=0
print('jet ranks B, (A,B), (B,D):',*[S.Matrix(v).jacobian([a,u,E,L]).subs({E:1,L:1}).rank()
      for v in [[u,*F],[a,u,*F],[u,*F,F[0],u,1/F[1],-F[2]/F[1]**3]]])
# D,A,B,C order. V from D's motion alone. No implicit differentiation
# on mirror B is needed to recover the polynomial at (a,u)=(-2,0).
Q=(f-a)/(u-a)
s=f.diff(u)
w=S.exp(u)
wd=-w/s
# 2*t_AB times b_D and b_B, respectively
BD=s-Q
BB=1-Q/s
assert zero(BD*wd+BB*w)
V=-BD*wd
assert zero(V-w*(1-Q/s))
def pencil(ff,ww,aa,uu):
    qq=S.cancel((ff-a)/(u-a))
    hh=S.cancel(a*(1-qq))
    J=S.Matrix([qq,hh]).jacobian([a,u])
    d=S.simplify(J.inv()*S.Matrix([1,-z]))
    def op(v):
        return S.cancel(d[0]*v.diff(a)+d[1]*v.diff(u))
    val=(ff.diff(u)-qq)*ww/ff.diff(u)
    return S.factor(values(op(op(val)),aa,uu))
# jets through orders 3,2 suffice to differentiate twice
P=pencil(f.series(u,0,4).removeO(),w.series(u,0,3).removeO(),-2,0)
assert P!=0 and P.subs(z,0)==0
print('B residual 0; C from D:',P,'; line translation:',pencil(-u,S.Integer(1),3,1))
# Full grid for concurrent lines with the product-of-reflections identity.
# Test it by tracing x=t^2*y+1 round the mirrors; skip degenerate lines.
slopes=[-3,-2,-1,1,2,3]
def sweep(ms,T):
    tt,hh=S.Integer(T),S.Integer(1)
    yy=[]; xx=[]; ts=[]
    for m in ms:
        if tt**2 in (m,-m):return 'tangent/normal'
        b=hh/(m-tt**2)
        yy.append(b); xx.append(m*b); ts.append(tt)
        hh,tt=-m*hh/tt**2,m/tt
    assert (tt,hh)==(T,1)
    H=S.zeros(4)
    for j in range(4):
        i=j-1
        X,Y=xx[j]-xx[i],yy[j]-yy[i]
        assert X*Y!=0 and X==ts[j]**2*Y
        vv=S.Matrix([ms[i]*Y-X,X-ms[j]*Y])
        hess=-ts[j]*Y*vv*vv.T/(4*X**2*Y**2)
        for k,l in product(range(2),repeat=2):H[i+k,i+l]+=hess[k,l]
    assert H.rank()==2
    K=S.Matrix.hstack(*H.nullspace())
    # Vandermonde rank = number of distinct projective rows.
    return len({(1,b/a) if a else (0,1) for a,b in K.tolist()})
counts=Counter(sweep(ms,t0) for ms in product(slopes,repeat=4)
               if ms[0]*ms[2]==ms[1]*ms[3] and all(ms[j]!=ms[j-1] for j in range(4))
               for t0 in range(1,6))
print('line sweep by quartic rank:',dict(counts))
# All subsets including infinity in a small projective grid
grid=[(1,k) for k in range(-3,4)]+[(0,1)]
n=0
for k in range(3,7):
    for vs in combinations(grid,k):
        for degree in [4,k-1]:
            M=S.Matrix([[S.binomial(degree,j)*p**(degree-j)*r**j for j in range(degree+1)] for p,r in vs])
            assert M.rank()==min(k,degree+1)
            n+=1
print('binary ranks checked:',n)
# Non-billiard, actual germs at infinity: x_n = (exp(1/y)-1)^n.
# Relative form on z=exp(1/y)-1 at y=3, and its pullback z=t^e.
def resweight(F,v):
    return abs(S.residue(F,v,-1))+abs(S.residue(-F.subs(v,1/u)/u**2,u,0))
weights=[]
for n in range(1,7):
    xn=z**n
    sn=-xn.diff(z)*(z+1)/9
    form=S.cancel(xn.diff(z)/sn)
    assert zero(-9*sn/(n*xn)-1-1/z)
    assert S.limit((S.exp(t)-1)**n/t**n,t,0)==1
    weights.append(resweight(form,z))
    for e in range(1,7):
        pull=S.cancel(form.subs(z,t**e)*e*t**(e-1))
        assert zero(pull+9*e*t**(e-1)/(t**e+1))
        # poles = e simple roots with residue -9, and infinity
        assert S.gcd(t**e+1,e*t**(e-1))==1
        assert S.residue(-pull.subs(t,1/u)/u**2,u,0)==9*e
for i,j in permutations(range(1,7),2):
    assert R(i,j)==weights[j-1]*i/(weights[i-1]*j)
print('weights at y=3:',weights,'; 36 covers, 30 ordered unequal ratios OK')
# Higher-pole case, and disconnected-fiber example from the paper
W=[]
for n in range(1,7):
    pull=(t**n).diff(t)
    assert -S.cancel(-pull.subs(t,1/z)/z**2).as_leading_term(z).as_powers_dict()[z]-1==n
    total=0
    for root in [-3,3]:
        omega=2*root/(n*z)
        assert zero(omega.subs(z,t**n)*(t**n).diff(t)-2*root/t)
        total+=abs(S.residue(omega,z,0))+abs(S.residue(-omega.subs(z,1/u)/u**2,u,0))
    W.append(total)
    assert n*total==24
print('higher poles OK; disconnected weights:',W)
# Same lower jets, arbitrary fourth derivative. Verify the change in the
# inverse fourth jet by power-series reversion through order 4.
lam=S.symbols('lam')
P0=f.series(u,0,5).removeO()-2+lam*u**4/24
B=S.Integer(0)
for j in range(1,5):
    B+=((u-S.expand(P0.subs(u,B))).expand().coeff(u,j))*u**j
print('fourth jet perturbation (B,D):',24*P0.coeff(u,4),24*B.coeff(u,4))
assert 24*B.coeff(u,4)==-380-lam
# Horizontal limit for symmetric and circle cases
s0,F0=S.symbols('s0 F0')
assert S.cancel((F0-s0**2*u/q)/(1-s0**2/q)).limit(q,S.oo)==F0
ratios=[S.cancel(v/circle_Q).subs(u,a) for v in ys[2:]]
assert ratios==[-a**3/4,-a**3]
print('horizontal symmetric C_y = F0; circles C_y/q, D_y/q =',
      ratios)
# Independent checks of the R1 balances with formal leading data
U,V,G,F,Z,alpha,beta,p=S.symbols('U V G F Z alpha beta p',nonzero=True)
# alpha=a'/(c-a), beta=b'/(c-b)
Q0=U**2*G**2*beta**2
R0=V**2*F**2*alpha**2
bal=S.cancel((Q0*R0-V**2*F**2/((1+U)**2*Z**2)).subs(Z,-G/Q0))
assert zero(bal/(Q0*V**2*F**2)-alpha**2+(U*beta/(1+U))**2)
N=1+1/p
crit=S.solve(N/z+1/(1-z),z)
assert crit==[1+p] and zero((1-p**2/(1-z)).subs(z,1+p)-1-p)
assert zero(-p*(N-1)+1)
cycle=S.factor(S.together((1/U)/(U**2/(1+U))-U/(1+U)).as_numer_denom()[0])
print('R1 (7) OK; critical point',crit,'; cycle',cycle,'rational roots',S.polys.polytools.ground_roots(cycle))
