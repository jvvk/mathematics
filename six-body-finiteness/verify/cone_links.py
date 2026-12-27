"""One-variable checks for the transverse and parallel estimates."""
from sympy import symbols, Rational as F, cancel, Poly
from itertools import product
from grid_limits import check
x=symbols('r')
# gap estimate with h=l^(1/3), h in [1,1.59]
h=x
u=h**-6
v=6/h
p=v-1+u-1/(v-1)
check(cancel(p*h**6*(6-h)),1,F('1.59'))
check(cancel((p**3-27*v*v*u/(v-1))*h**18*(6-h)**3),1,F('1.59'),5)
print('gap ok')
# giant f, x=(sqrt(f)/(sqrt(f)-1))^(1/3)
y=x**3
q=x**6
d=F('2.1')+F('1.8')*(y-1)
for i,j,k,l in product([1,q],repeat=4):
    S=i+j+k+l+1
    B=F(1,2)*(S**2-i*i-j*j-k*k-l*l-1)
    W=(3*(S+B*(y-1)**2/y**2)-2*d*(j+l))*d*d-2*S+j+l-6*(i**3/(x**2 if j==q else 1)+k**3/(x**2 if l==q else 1))
    check(cancel(W*x**6),1,F('1.206'),5)
print('large f ok')

def positive(p):
    p,den=cancel(p).as_numer_denom()
    assert den.is_number and den>0
    H=Poly(p,x)
    assert min(H.all_coeffs())>0
    print(H.degree(),min(H.all_coeffs()))
Z=F('2.25')*(1+x)**5-F('.463')*(1+2*x)-F('63.1')*x**3
check(Z,0,2,4)
positive(Z.subs(x,2+x))
u=(2+x)**2
q=u/(1+x)**2
# Ratio above four, endpoint q
positive((1+x)**6*(F('2.25')*(u+1+q)**5-(1+u*u)**2*(u+1+2*q+F('5.5')*q**3))*(1+x)**4)
for i,J,K,L,f,d,g in [
    (3,[3,4],[1,4],[1,4],F(49,9),4,'1.27'),
    (4,[1,4],[1,4],[1,4],4,4,'1.23'),
    (3,[3,4],[1,F('5.61')],[1,F('5.61')],4,5,'1.23'),
    (2,[4,6],[1,4],[1,4],4,4,'1.23'),
    (1,[6],[1,F('2.86')],[1,F('2.86')],F('2.86'),F('2.5'),'1.23')]:
    def gap(j,k,l):
        a=[F(i),j,k,l,1,f]
        M=sum(a)
        P=F(1,2)*(M*M-sum(x*x for x in a))
        return 3*P/f-2*d*j-2*F('1.7')*l-(M-l-f+6*k**3)/d**2-F(g)*M/F('1.7')**2
    v=min(gap(*p) for p in product(J,K,L))
    if len(J)==1:assert gap(7,1,1)>gap(6,1,1)
    print('corner minimum',float(v))
    assert v>0
