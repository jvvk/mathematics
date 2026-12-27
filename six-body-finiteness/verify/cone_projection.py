from sympy import Poly, symbols
s,t,v=symbols('s t v')
s,t,v=[Poly(x,s,t,v) for x in (s,t,v)]
def check(A,B,C,j,inf=False):
    # a,b,L given as numerator denominator
    a,x=A;b,y=B;L,z=C
    P=a*(b*z+L*y)+b*L*x+(3*L-6*z)*x*y
    if inf:P=a*(b*z+L*y)
    if j:
        N=a*(4*b*z+L*y)+b*L*x
        if inf:N=a*(4*b*z+L*y)
        R=(4*L*y+b*z)*(L*y+b*z-3*y*z)
        D=4*(L*y+2*b*z)*(L*y+b*z)
    else:
        N=a*(b*z+4*L*y)+b*L*x
        R=4*b*z+(L-3*z)*y
        D=4*(b*z+2*L*y)
    H=P**3*D**2-N**3*R**2
    assert min(H.coeffs())>0 and H.coeff_monomial(1)>0
    for a0 in ([0, H.degree(1)] if y!=1 else [0]):
        for b0 in ([0, H.degree(2)] if z!=1 else [0]):
            assert H.coeff_monomial((0,a0,b0))>0
    print(j,inf,H.degree_list(),len(H.coeffs()),min(H.coeffs()),sum(e<0 for e in map(int,H.coeffs())))
def interval(x,l,h):
    return (l+h*x,1+x)
check((4,1),interval(t,1,16),(4+v,1),0)
check(((2+s)**2,1),((1+s)**2+(2+s)**2*t,(1+s)**2*(1+t)),(4+v,1),0)
check((4,1),(1+t,1),(4+v,1),1)
check((16,1),interval(t,1,4),interval(v,4,16),1)
check((1,1),(9+16*t,9+9*t),(36+64*v,9+9*v),1,True)
check((2,1),(1+t,1),(4+v,1),0)
