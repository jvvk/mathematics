"""Independent checks of the proofs in the paper. All computations over exact fields."""
from itertools import product, combinations_with_replacement
from fractions import Fraction as F
import sympy as S
from sympy import Matrix as M
print("SymPy",S.__version__)
def zero(expr):
    assert S.cancel(expr)==0, expr

s,q,z,Y,k,u,v,p,d,r,t,G,K,Z,U,V,a,b,A,B = S.symbols(
    's q z Y k u v p d r t G K Z U V a b A B', nonzero=True)
R=lambda s: M([[0,s],[S.S.One/s,0]])
assert R(s)**2==S.eye(2) and R(s)*M([s,1])==M([s,1])
assert R(s).T*R(1)*R(s)==R(1)
vx,vy=R(s)*M([q,1])
zero(q*vx/vy-s**2)
# (2),(3). Use the actual chord, t=q_in/s^2. B held fixed on a
# line, A moves. Puiseux examples have subleading terms on both axes.
count=0
for j in range(1,10):
    for i in list(range(-9,0))+list(range(1,j)):
        for c0,xB,yB,sl,coef in [(0,2,3,2,-3),(2,0,0,-1,1)]:
            y=z**(-j)*(1+2*z)
            x=c0+coef*z**(-i)*(1-3*z)
            slope=S.diff(x,z)/S.diff(y,z)
            inc=(x-xB)/(y-yB)
            out=slope**2/inc
            intercept=x-y*out
            # Leading coefficient and exponent in z, without taking roots
            def lt(f):
                num,den=S.fraction(S.together(f))
                n,cn=S.Poly(num,z).terms()[-1]
                m,cm=S.Poly(den,z).terms()[-1]
                return n[0]-m[0],cn/cm
            et,ct=lt(inc/sl**2)
            eq,cq=lt(out)
            eh,ch=lt(intercept-c0)
            if i<0:
                rate=S.Rational(-i,j)
                assert (et,ct)==(j,S.Rational(c0-xB,sl**2))
                assert (eh,ch)==(et*rate,coef)
                assert eq==et*(1+2*rate) and eq-j==2*eh
                zero(cq-ct*rate**2*ch**2*sl**2/(c0-xB)**2)
            else:
                rate=S.Rational(i,j)
                assert (et,ct)==(j-i,S.Rational(coef,sl**2))
                assert (eq,cq)==(et,ct*rate**2*sl**2)
                assert (eh,ch)==(-et*rate/(1-rate),(1-rate**2)*coef)
            count+=1
print("Puiseux chord and intercept:",count,"passed")
# Horizontal = 0, vertical = 1. From either side, the first fixed
# vertex forces the next vertex fixed, with the same outgoing slope limit.
survive=[]
for bits in product('VF',repeat=3):
    vertices='VV'+''.join(bits)
    edge={}
    def walk(start,step):
        j,h=start,0
        for _ in range(5):
            h=1-h
            nxt=(j+step)%5
            ix=j if step==1 else nxt
            if edge.setdefault(ix,h)!=h: return False
            if vertices[nxt]=='F':
                if vertices[(nxt+step)%5]!='F': return False
                ix=nxt if step==1 else (nxt-1)%5
                return edge.setdefault(ix,h)==h
            j=nxt
        return h==0
    if walk(1,1) and walk(0,-1): survive.append(bits)
assert [''.join(m) for m in survive]==['FFF']
print("CDE masks: 8 tested, surviving",[''.join(m) for m in survive])
# (4)-(6) and (10). Test the possible leading orders in each
# intercept, allowing arbitrary higher terms after cancellation.
rates=sorted({F(i,j) for i in range(1,9) for j in range(1,7)})
types=[(1+2*x,x) for x in rates]+[(F(1),-x) for x in rates]
counts=[0]*3
trials=0
for (m,h),(n,f) in combinations_with_replacement(sorted(types),2):
    mid=(m+n)/2
    # Include boundaries for all orders, and an independent grid for d.
    for dep in set(rates+[m,n,mid,mid/2,m-h,n-f,mid-h,mid-f]):
        if dep<=0 or dep==mid: continue  # no log terms
        trials+=1
        possible=True
        cancels=0
        for order,target in [(m,h),(n,f)]:
            lead=min(mid,order)-dep
            if lead==target or lead==0 and target>0: continue
            if order==mid and lead<target:
                cancels+=1
            else: possible=False
        if cancels==2 and (dep-mid)**2!=dep**2: possible=False
        if m<n:
            expected=m>1 and dep==1+h
            case=0
        elif m>1:
            expected=dep==1+h
            case=1
        else:
            expected=dep==1+max(-h,-f)
            case=2
        assert possible==expected,(m,n,h,f,dep)
        counts[case]+=possible
print("D order tests:",trials,"survivors by case",counts,"exceptions 0")
# Symbolic leading terms, (5), (7), (8), (9), (10).
zero((r-d)*K/(-d*Z)-(d-r)*K/(d*Z))
# A and B denote squared log derivatives. Solve the balance for A.
U0=u**2*G**2*B
Z0=-G/U0
sol=S.solve(U0*v**2*K**2*A-v**2*K**2/((1+u)**2*Z0**2),A)[0]
zero(sol-B*u**2/(1+u)**2)
zero(((1+u)-(1+2*u))/(1+u)+u/(1+u))
zero((U*Z/K)*(V*Z/K)-U*V*Z**2/K**2)
# G^(1/u)=k^(1/u)*b'^2/(c-b). A=c-b, B=b'^2
zero(G**2*(B/A)/(u**2*G**2*B/A**2)-A/u**2)
N=2+1/u
zero(1-(N-1)*u/(1+u))
N=1+1/p
crit=S.solve(N/z+1/(1-z),z)[0]
invol=1-p**2/(1-z)
zero(crit-1-p)
zero(invol.subs(z,crit)-crit)
zero(invol.subs(z,invol)-z)
zero(S.diff(N/z+1/(1-z),z).subs(z,crit)-1/(p**2*(1+p)))
zero((d-1)-((d-1)/d)*d)
zero((p/(1-p))*(1-p)-p)
# (11)-(12): invert two successive ratios, check rational roots.
new=S.solve(p/(1+p)-1/(1+u),p)[0]
zero(new-1/u)
ratio=new/(u/(1+new))
poly=S.factor(S.together(ratio-u/(1+u)).as_numer_denom()[0])
assert S.expand(poly+(u**2-u-1)*(u**2+u+1))==0 and not S.ground_roots(poly,u)
print("Cycle numerator:",poly,"rational roots",S.ground_roots(poly,u))
# At every degree, test the two modulus conditions by eliminating z.
# If h=z^(n-1), the real resultant must vanish at h and n^2/h.
for n in range(2,26):
    f=sum(z**i for i in range(n))-n*n
    P=S.Poly(S.resultant(f,z**(n-1)-t,z),t)
    other=S.Poly(S.cancel(t**P.degree()*P.as_expr().subs(t,n*n/t)),t)
    assert P.gcd(other).degree()==0
print("Chord and modulus: N=2..25, 24 constant gcds")
# Direct closure tests on repeated monomials of degree -1 and 2.
prev,x,nxt=S.symbols('prev x nxt',nonzero=True)
for deg in [-1,2]:
    left=(prev-x)/(prev**deg-x**deg)
    right=(x-nxt)/(x**deg-nxt**deg)
    refl=S.cancel(left*right-1/(deg*x**(deg-1))**2)
    step=S.solve(refl,nxt)[0]
    aa,bb=1,z
    for _ in range(5): aa,bb=bb,S.cancel(step.subs({prev:aa,x:bb}))
    common=S.gcd(S.cancel(aa-1).as_numer_denom()[0],S.cancel(bb-z).as_numer_denom()[0])
    # closure forces the ratio z to be a fifth root of unity (degree -1) or 1 (degree 2)
    assert S.rem(S.Poly(z**5-1,z),S.Poly(common,z)).is_zero
    print("Degree",deg,"closure numerator gcd",S.factor(common))
# (Section 5) Compute the eliminant of the two length equations.
l,w1,w2,v1,v2,L=S.symbols("l w1 w2 v1 v2 L")
w=M([w1,w2])
vec=M([v1,v2])
D=l**2-vec.dot(vec)
H=l**2*S.eye(2)-vec*vec.T
elim=S.resultant(L**2-(w+vec).dot(w+vec),(2*l-L)**2-(w-vec).dot(w-vec),L)
zero(elim+16*(w.dot(H*w)-l**2*D))
zero(H.det()-l**2*D)
zero((H-l**2*S.eye(2)).det())
zero((w.dot(H*w)-l**2*D).subs(l**2,vec.dot(vec))-(w1*v2-w2*v1)**2)
for v0 in [(0,0),(1,S.I),(1,2)]:
    assert H.subs({v1:v0[0],v2:v0[1],l:3}).det()!=0
assert R(s)*R(q)*R(s)==R(s*s/q)
patterns=0
for mask in product([0,1],repeat=5):
    if 2<=sum(mask)<5:
        sums=[sum((mask*2)[j:j+3]) for j in range(5)]
        assert 2 in sums and (sum(mask)<4 or 3 in sums)
        patterns+=1
print("Reflection, coefficient identities, conic eliminant and",patterns,"mixed masks passed")
# Check the switch of fibre-product components in section 3.
# y=1/[z(z-1)] has deck involution z->1-z, both x functions separate sheets.
def order(expr,point):
    return S.cancel(expr.subs(z,z+point)).as_leading_term(z).as_coeff_exponent(z)[1]
def degree(expr):
    return max(S.degree(poly,z) for poly in expr.as_numer_denom())
Y=1/(z*(z-1))
xa=z*(z-1)**2
xb=xa**2
zero(Y-Y.subs(z,1-z))
for x in (xa,xb): assert S.expand(x-x.subs(z,1-z))!=0
def exps(x): return [order(x,i)/(-order(Y,i)) for i in (0,1)]
print("Two-sheet example:",exps(xa),exps(xb),"degree ratio",degree(xa)/degree(xb),
      "cross ratio of orders",exps(xa)[0]/exps(xb.subs(z,1-z))[0])
# Exhaust all ordered positive exponent quintuples with reduced numerator
# and denominator bounded by 4. Impose (11) in increasing orientation only.
grid=sorted({F(i,j) for i in range(1,5) for j in range(1,5)})
def allowed(row):
    for i in range(5):
        if row[i]==row[(i+1)%5]: continue
        start,inc=(i,1) if row[i]<row[(i+1)%5] else ((i+1)%5,-1)
        aa,bb,cc,dd,ee=[row[(start+h*inc)%5] for h in range(5)]
        if not (cc<ee and aa*(1+cc)==bb*cc and dd*(1+cc)==ee): return False
    return True
n=0
for row in product(grid,repeat=5):
    if len(set(row))==1: continue
    n+=1
    assert not allowed(row)
print("Nonconstant rate cycles:",n,"tested, 0 survived")
