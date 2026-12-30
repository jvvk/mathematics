"""Redundant exact geometric checks for the one-end formulas in PROOF.md."""
from sympy import Rational as Q, Matrix, sqrt, simplify
def test(C,M,E):
    S=1-C
    c,s=sqrt(C),sqrt(S)
    a,b=M+E,M-E
    P=a*b
    H=C*P-(M-1)**2
    B=S*M-1
    D=8*M-4-3*S*P
    F=2*M-3*S*P
    r=1+2*F/D
    j=r-4/D
    p=2*(F+3*b-2)/D
    q=2*(F+3*a-2)/D
    assert p>0 and q>0
    N=p*q
    W=(p+q-N+sqrt((p-q)**2+N*(2*p+2*q+N)))/2
    w=W+N
    f,g=p/W,q/W
    R=4*C*P/D
    def point(t,sgn,d):
        z=(3*S*t/2-1)/c
        y=sgn*3*s*t/2
        x=s*(M-1-3*(t*(B+sgn*C*E)+R*d)/2)/(c*sqrt(H))
        return Matrix([x,y,z])
    L=point(Q(0),1,0)
    plus=point(a,1,0)
    minus=point(b,-1,0)
    U=point(a*(1+r*f),1,f)
    V=point(b*(1+r*g),-1,g)
    n=Matrix([sqrt(S*H/C),s*E,B/c])
    m=Matrix([r*n[0],s*j*E,(r*B+4*C*M/D)/c])
    def area(x,y,z):
        t=(y-x).cross(z-x)
        return sqrt(simplify(t.dot(t)))/2
    A=area(L,plus,minus)
    I=area(minus,plus,U)
    J=area(minus,U,V)
    for normal,vertices,centroid in [(n,[L,plus,minus],(L+plus+minus)/3),
          (m,[plus,U,V,minus],(minus+U+(I*plus+J*V)/(I+J))/3)]:
        assert simplify(normal.dot(normal)-1)==0
        for x in vertices: assert simplify(x.dot(normal)-1)==0
        for x in normal-centroid: assert simplify(x)==0
    assert simplify((I+J)/A-w/W)==0
    print('C,M,E =',C,M,E,'r =',r,'check passed')
for case in [(Q(1,4),Q(4,3),Q(0)),(Q(1,4),Q(1),Q(1,8)),(Q(1,5),Q(5,4),-Q(1,12))]:
    test(*case)
