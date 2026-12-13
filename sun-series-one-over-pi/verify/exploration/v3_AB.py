"""V3: identities (A) h = J g + F Lg and (B) (symmetric-square ODE with b from the Schwarzian formula)
on each curve, checked on series computed here from the double series. Independent of Codex code."""
import sys
from fractions import Fraction as Fr
import sympy as S
exec(open('v1_pde_curves.py').read().split("bad=")[0])  # a(j,l)
z=S.symbols('z'); N=int(sys.argv[2]) if len(sys.argv)>2 else 36
def ser(expr):
    s=S.series(expr,z,0,N).removeO(); return [Fr(int(S.fraction(c)[0]),int(S.fraction(c)[1])) for c in [S.Poly(s,z).coeff_monomial(z**i) for i in range(N)]]
def mul(A,B):
    C=[Fr(0)]*N
    for i,x in enumerate(A):
        if x:
            for j in range(N-i): C[i+j]+=x*B[j]
    return C
X30=None
case=int(sys.argv[1])
if case in (3,4):
    U=4*z*(1-3*z)/(1-4*z); V=4*z**4/(1-4*z); X=1/z; w2=(1+z)*(1-3*z)*(1-8*z); M=30
    J=6*z*(z-1)*(4*z-1)/(5*(18*z**2-8*z+1)); F=2*(z+1)*(3*z-1)*(4*z-1)/(5*(18*z**2-8*z+1))
elif case==2:
    A=5*z**2-8*z+4; B=17*z**2-12*z+4
    U=z*A/(3*z-2)**2; V=z**2*(z-1)**3/(3*z-2)**2; X=16*(1/z-1)**2; w2=(1-z)**2*(1-2*z)*A/(2-3*z)**2; M=10
    J=-z*(5*z-2)*(7*z**2-16*z+8)/(20*(z-1)**2*B); F=3*(3*z-2)*A/(10*(z-1)*B)
else:
    A=z**2-8*z+8; B=z**2+2*z-4; C=(z**2+8)*(9*z**2-16*z+8)
    U=-z*(3*z-4)*(z**2+4*z-8)**2/(2*(z+2)*A**2); V=z**4*B**3/(8*(z+2)**3*A**2); X=(4/z-1)**2-1
    w2=-B**2*(3*z-4)*(z+4)*(z-1)*(z-2)/(4*(z+2)*A**2); M=30
    J=-3*z*(z-4)*(z-2)*(z**2+8*z-8)/(10*C); F=-(z+2)*(z+4)*(3*z-4)*A/(10*C)
Us=ser(U); Vs=ser(V)
# min orders
ou=next(i for i,c in enumerate(Us) if c); ov=next(i for i,c in enumerate(Vs) if c)
Up=[[Fr(1)]+[Fr(0)]*(N-1)]
while len(Up)*ou<N: Up.append(mul(Up[-1],Us))
Vp=[[Fr(1)]+[Fr(0)]*(N-1)]
while len(Vp)*ov<N: Vp.append(mul(Vp[-1],Vs))
g=[Fr(0)]*N; h=[Fr(0)]*N
for j in range(len(Up)):
    for l in range(len(Vp)):
        if j*ou+l*ov>=N: continue
        T=mul(Up[j],Vp[l]); c=a(j,l)
        for i in range(N): g[i]+=c*T[i]; h[i]+=(j+l)*c*T[i]
L=lambda s:[i*x for i,x in enumerate(s)]
def pol(e): return ser(e)
# (A): h - J g - F Lg, compare as series: multiply through by denominators
Jn,Jd=S.fraction(S.together(J)); Fn,Fd=S.fraction(S.together(F))
lhs=[x-y-w for x,y,w in zip(mul(ser(Jd*Fd),h), mul(ser(Jn*Fd),g), mul(ser(Fn*Jd),L(g)))]
print('case',case,'(A) residual zero to order',N,':', all(x==0 for x in lhs))
# (B)
Hm={30:lambda X:X*(X-8)*(X-4)*(X-3)*(X+1), 10:lambda X:X*(X-16)*(X+4)}[M]
Nm={30:lambda X:X**8-22*X**7+225*X**6-1292*X**5+4436*X**4-8304*X**3+5124*X**2+2016*X+6912,
    10:lambda X:X**4-16*X**3+224*X**2+976*X+3840}[M]
SM=Nm(X)/(2*Hm(X)**2)
Xp=S.diff(X,z); schw=S.diff(X,z,3)/Xp-S.Rational(3,2)*(S.diff(X,z,2)/Xp)**2
p=S.cancel(z*S.diff(w2,z)/(2*w2)); Lp=S.cancel(z*S.diff(p,z))
b=S.cancel((z**2*(SM*Xp**2+schw)-S.Rational(1,2)+Lp+p**2/2)/2); Lb=S.cancel(z*S.diff(b,z))
print('   p(0)=',S.limit(p,z,0),' b(0)=',S.limit(b,z,0))
c2=3*p; c1=Lp+2*p**2+4*b; c0=2*Lb+4*p*b
den=S.lcm_list([S.fraction(S.together(e))[1] for e in (c2,c1,c0)])
Lg=L(g); L2g=L(Lg); L3g=L(L2g)
res=[sum(t) for t in zip(mul(ser(den),L3g),mul(ser(S.cancel(den*c2)),L2g),mul(ser(S.cancel(den*c1)),Lg),mul(ser(S.cancel(den*c0)),g))]
print('   (B) residual zero to order',N,':', all(x==0 for x in res), ' g starts', [str(x) for x in g[:6]])
