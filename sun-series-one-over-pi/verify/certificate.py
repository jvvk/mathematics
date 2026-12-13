import sympy as S
if not __debug__:
    raise SystemExit("run without -O: every check here is an assert statement")
z,u,v,m,k=S.symbols('z u v m k')
P=m*(m+k)-u*(m+k+S.Rational(1,2))*(m+3*k+1)
Q=2*u**2*k*(k+m+S.Rational(1,2))+2*u*k*(2*k-m)-12*v*m*(m+3*k+1)
j,l=S.symbols("j l")
# divide coefficient by a(j-1,l), at j,l>=1
assert S.cancel((Q.coeff(u,1).subs({k:l,m:j-1})+Q.coeff(u,2).subs({k:l,m:j-2})*(j-1)*(j+l-1)/((j+l-S.Rational(3,2))*(j+3*l-1))+Q.coeff(v,1).subs({k:l-1,m:j})*l**3/(j*(j+3*l-1)*(j+3*l-2))))==0
def deriv(f,a,b):
    return S.expand(a*(m*f+u*f.diff(u))+b*(k*f+v*f.diff(v)))
basis=[1,m,k,m*k,m**2,k**2,m**3,m**2*k,m*k**2,k**3]
def row(f):
    poly=S.Poly(f,m,k)
    return S.Matrix([[poly.coeff_monomial(e) for e in basis]])
def fac(M):return M.applyfunc(S.factor)
def connection(U,V,a,b):
    def sub(f):return row(f).subs({u:U,v:V})
    L=S.Matrix.vstack(*[sub(t) for f in [P,Q] for t in [f,deriv(f,1,0),deriv(f,0,1)]])
    T=fac(-L[:,4:].inv(method="DM")*L[:,:4])
    R=S.eye(4).col_join(T)
    return fac(S.Matrix.vstack(*[row(e*(a*m+b*k)) for e in basis[:4]])*R)
def along(c,M):return fac(z*c.diff(z)+c*M)

# The Schwarzian of the local inverse of R as a rational function of X.
def schwarzian(level,X):
    if level==30:
        N=X**8-22*X**7+225*X**6-1292*X**5+4436*X**4-8304*X**3+5124*X**2+2016*X+6912
        H=X*(X-8)*(X-4)*(X-3)*(X+1)
    else:
        N=X**4-16*X**3+224*X**2+976*X+3840
        H=X*(X-16)*(X+4)
    return N/(2*H**2)

def check(level,U,V,X,w2,J,F):
    print('Checking level',level,'X =',X)
    M=connection(U,V,S.factor(z*U.diff(z)/U),S.factor(z*V.diff(z)/V))
    g=S.eye(4)[:1,:]
    h=S.Matrix([[0,1,1,0]])
    g1=along(g,M)
    g2=along(g1,M)
    g3=along(g2,M)
    # Linear relation. A row vanishing at z=0 stays zero on the solution.
    e=fac(h-J*g-F*g1)
    de=along(e,M)
    lam=S.factor(de[0,1]/e[0,1])
    assert fac(de-lam*e)==S.zeros(1,4)
    assert lam.subs(z,0)==0 and e.subs(z,0)[0,0]==0 and not e.subs(z,0).has(S.zoo,S.nan)
    print('lambda =',lam)
    # The ordinary Schwarzian in z, then in log(z).
    W=S.factor(schwarzian(level,X)*X.diff(z)**2+X.diff(z,3)/X.diff(z)
               -S.Rational(3,2)*(X.diff(z,2)/X.diff(z))**2)
    assert w2.subs(z,0)==1
    p=S.factor(z*w2.diff(z)/(2*w2))
    b=S.factor((z**2*W-S.Rational(1,2)+z*p.diff(z)+p**2/2)/2)
    assert p.subs(z,0)==b.subs(z,0)==0
    assert fac(g3+3*p*g2+(z*p.diff(z)+2*p**2+4*b)*g1+
               (2*z*b.diff(z)+4*p*b)*g)==S.zeros(1,4)
    print('symmetric square verified, b =',b)
    return (U,V,X,w2,J,F,p)

def value(data,poly,diag,y2,y_sq,mult,alpha,beta,u0,v0):
    U,V,X,w2,J,F,p=data
    def red(expr):
        n,d=S.fraction(S.cancel(expr))
        return S.rem(n*S.invert(d,poly,z),poly,z)
    assert red(U-u0)==red(V-v0)==red(diag(X))==0
    print('at',poly,'= 0, R =',red(X))
    lx=z*X.diff(z)
    coeff=red(alpha*J+beta+alpha*F*(lx*y2(X)/2-z*lx.diff(z)/lx-p))
    assert coeff==0
    constant_sq=red((alpha*F*mult)**2/(4*y_sq*w2))
    print('g coefficient =',coeff,'squared pi multiple =',constant_sq)
    return constant_sq

def run():
    rat=S.Rational
    # (3), (4)
    data=check(30,4*z*(1-3*z)/(1-4*z),4*z**4/(1-4*z),1/z,
         (1+z)*(1-3*z)*(1-8*z),6*z*(z-1)*(4*z-1)/(5*(18*z**2-8*z+1)),
         2*(z+1)*(3*z-1)*(4*z-1)/(5*(18*z**2-8*z+1)))
    assert value(data,6*z+1,lambda X:X+6,lambda X:-rat(122,315),rat(7,60),
                 1,357,103,-rat(3,5),rat(1,540))==8100
    assert value(data,9*z-1,lambda X:X-9,lambda X:rat(56,45),rat(1,15),
                 1,1,0,rat(8,15),rat(4,3645))==rat(100,9)
    # (2)
    A=5*z**2-8*z+4
    B=17*z**2-12*z+4
    data=check(10,z*A/(3*z-2)**2,z**2*(z-1)**3/(3*z-2)**2,16*(1/z-1)**2,
        (1-z)**2*(1-2*z)*A/(2-3*z)**2,
        -z*(5*z-2)*(7*z**2-16*z+8)/(20*(z-1)**2*B),
        3*(3*z-2)*A/(10*(z-1)*B))
    poly=10*z**3-25*z**2+20*z-4
    C=value(data,poly,lambda X:X**3-88*X**2-112*X-256,
        lambda X:(831*X**2-73432*X-64144)/143360,rat(1,2),
        2,4,1,rat(1,2),-rat(1,40))
    d=S.expand(5*C/6-10)
    assert d==15*z**2-75*z/2+20 and S.rem(d**3-75*d-290,poly,z)==0
    # (1)
    A=z**2-8*z+8
    B=z**2+2*z-4
    C=(z**2+8)*(9*z**2-16*z+8)
    data=check(30,-z*(3*z-4)*(z**2+4*z-8)**2/(2*(z+2)*A**2),
        z**4*B**3/(8*(z+2)**3*A**2),(4/z-1)**2-1,
        -B**2*(3*z-4)*(z+4)*(z-1)*(z-2)/(4*(z+2)*A**2),
        -3*z*(z-4)*(z-2)*(z**2+8*z-8)/(10*C),
        -(z+2)*(z+4)*(3*z-4)*A/(10*C))
    C=value(data,3*z**2+8*z-8,lambda X:X**2-20*X+60,
        lambda X:(223*X-3270)/1620,rat(1,6),
        2,6,1,rat(3,4),-rat(1,432))
    assert S.expand(C-rat(576,625)*(375+120*(3*z+4)/2))==0
    print('All four checks passed.')
if __name__=='__main__':
    run()
