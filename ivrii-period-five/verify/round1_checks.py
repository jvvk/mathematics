"""Small-case checks for the five-mirror calculation. Run python3 -B round1_checks.py."""
from fractions import Fraction as F
import sympy as s

# A horizontal edge between variable finite vertices. Walk in from each end.
# If at least one of C,E stays finite and variable we can keep walking.
# A reflected line at a first escape has the same limiting affine direction.
for k in range(3, 6):
    print("period", k)
    for run in range(k-1):
        finite=k-run
        if run == 0:
            print("  all moving: alternating cycle", "OK" if k%2==0 else "conflict")
        elif run <= 2:
            print("  fixed block",run,": end directions", "V", "VH"[(finite-2)%2])
        else:
            print("  fixed block",run,": middle vertex to analyze")

# For x=K Y^p, incident from (b,0), Q=dx/dy, H=x-QY.
Y,b=s.symbols('Y b',positive=True)
for p in [F(-2),F(-1),F(-1,2),F(1,3),F(1,2),F(2,3)]:
    x=Y**p
    Q=s.diff(x,Y)**2/((x-b)/Y)
    H=x-Q*Y
    m=1-2*p if p<0 else 1-p
    print(f'p={str(p):>4}  Q*Y^({m}) -> {s.limit(Q*Y**m,Y,s.oo)}  H/x -> {s.limit(H/x,Y,s.oo)}')

# Check the two successive unequal-rate transitions.
vals=sorted({F(i,j) for i in range(1,21) for j in range(1,21)})
print("rational u tested",len(vals))
matches=[u for u in vals if (1/u)/(u*u/(1+u)) == u/(1+u)]
assert matches==[]
print("matches", matches)
u=s.Symbol('u',positive=True)
diff_=s.factor((1/u)/(u*u/(1+u))-u/(1+u))
assert s.cancel(diff_*u**3*(u+1)+(u**2-u-1)*(u**2+u+1))==0
print("difference",diff_)
g,p=s.symbols('g p',positive=True)
h=1-p**2/(1-g)
N=1+1/p
print("log derivative",s.factor(N/g+1/(1-g)))
assert s.cancel((N/g+1/(1-g)).subs(g,1+p))==0 and s.cancel(h.subs(g,1+p)-(1+p))==0
print("h(1+p)",s.cancel(h.subs(g,1+p)))

# y=x^n, CD requires the chord sum n^2; |z|^(n-1)=n.
for n in range(2,9):
    R=n**(1/(n-1))
    assert sum(R**j for j in range(n)) < n*n
    print(f'n={n} chord sum bound {sum(R**j for j in range(n)):.6f} < {n*n}')

# Leading-coefficient identities after clearing fractional powers.
v,A,B,G,F,Z=s.symbols("v A B G F Z", nonzero=True)
# A=a'/(c-a), B=b'/(c-b); the asymmetric balance has Z=-G/U.
U=u**2*G**2*B**2
V=v**2*F**2*A**2
asym=s.factor((U*V-(v*F/((1+u)*Z))**2).subs(Z,-G/U)/(U*v**2*F**2))
assert s.simplify(asym-(A**2-(u*B/(1+u))**2))==0
print("unequal orders, normalized residual",asym)
# Equal bounded orders: G^N/U = g^N/(1-g) times K^(N-1)*Z.
# Equal unbounded orders: g(1-g)^l is proportional to Z^l/K^(1+l).
assert s.cancel(1-p*(N-1))==0
print("power of Z after bounded cancellation",s.cancel(1-p*(N-1)))
ell=p/(1-p)
assert s.cancel(ell-p*(1+ell))==0
print("power of Z after unbounded cancellation",s.cancel(ell-p*(1+ell)))
