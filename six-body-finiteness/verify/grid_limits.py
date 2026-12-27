"""Rational certificates for the grid estimates in Part VIII."""
from sympy import symbols, Poly, Rational as F, binomial, cancel
from itertools import product
r=symbols('r')
def check(p,l,h,depth=0):
    # Bernstein coefficients on [l,h], clearing positive denominators.
    p,den=cancel(p).as_numer_denom()
    assert (den.is_number and den>0) or (l>0 and min(Poly(den,r).all_coeffs())>=0)
    p=Poly(p,r)
    l,h=map(F,[l,h])
    n=p.degree()
    a=[p.nth(i) for i in range(n+1)]
    c=[(h-l)**i*sum(a[j]*binomial(j,i)*l**(j-i) for j in range(i,n+1)) for i in range(n+1)]
    coeff=[sum(c[j]*binomial(i,j)/binomial(n,j) for j in range(i+1)) for i in range(n+1)]
    if min(coeff)<=0:
        if depth>0:
            check(p.as_expr(),l,(l+h)/2,depth-1)
            check(p.as_expr(),(l+h)/2,h,depth-1)
        else:
            raise AssertionError((l,h,float(min(coeff)),float(p.eval(l)),float(p.eval(h))))

def phase(b,L,D,l,h,cut):
    # sqrt((1+b)(r^2+b/r^4)-b lambda^2/r^4) + L lambda <= D
    if l<cut:
        stop=min(h,cut)
        check(1-r**3-3*L*r*r,l,stop)
        check(D-3*r/2-L*(1-r**3),l,stop,5)
    if h>cut:
        start=max(l,cut)
        check(D,start,h)
        check(D**2*b*r**4-(1+b)*(r**6+b)*(b+L**2*r**4),start,h,5)

def collapsed():
    for l,h,k in [('0','1.4',47),('1.4','1.6',41),('1.6','2',27)]:
        s=3-r
        check((F('9.35')-F('1.07')*r)**3-s**2*(F('.52')*s**3+F('1.31')*r*(F('.68')*s**2+k*r**2)),l,h)
    print('collapse ok')

def largegap(D,t,slopes):
    d=[F('0'),F('.5'),F('.72'),F('.92')]
    b=r**3/2
    for x,y in zip(d,d[1:]):
        for u in [x,y]:
            j=d.index(u)
            c=u**3/2
            slope=F(slopes[j])
            p=(D*(1+c)+slope*(r**3-1))*r**2-r**3-c
            # Split the positive half-line at 3.
            check(p,1,3,8)
            check(p.subs(r,3+r),0,1)
            assert min(Poly(p.subs(r,3+r),r).all_coeffs())>0
        g=F(slopes[d.index(x)])
        L=(g+(F(slopes[d.index(y)])-g)*(r**3-x**3)/(y**3-x**3))/(t*(1-t))
        phase(b,L,D*(1+b),x,y,F('.614'))
    print('large gap',D,'ok')

def independent():
    phase(r**3/2,F('.751'),F('1.302')+F('.9')*r**3,F(0),F(1),F('.575'))
    print('independent ok')

def projection(q,t,T,k,D):
    H=F('1.4')
    w=F('.78')
    p=k*t/(2-t)
    for b,l,h in [(r**3/2,F(0),F('1.101')),(F(2,3),F('1.1'),F('1.2'))]:
        for alt in [0,1]:
            E=(1-(1+b)*(k-p))*(1-alt)
            B=(2*H+1/H**2)/3+b+2*E*w*T/3
            C=E*t*T*T/(3*w*w)+(b+(1+b)*(k+p))/2 if not alt else (1+b)*(1+2*p)
            L=T*T/(3*H**2)+E/(3*w**2)+2*p*(1+b)*T*T/F('.98')
            for a,z in product([1,q,1/q],repeat=2):
                if max(1,a,z)/min(1,a,z)>q:continue
                limit=D*(1+b)*(1+a+z)-B*a-C*z-2*E*w/3
                phase(b,L,limit,l,h,F('.55'))
    print('projected',D,'ok')

if __name__=='__main__':
    collapsed()
    independent()
    largegap(F('1.237'),F('.21'),['.1185','.1048','.083','.06'])
    largegap(F('1.28'),F(1,6),['.108','.0956','.0758','.054'])
    projection(F('1.5'),F('.21'),F('1.126'),F('.55'),F('1.237'))
    projection(F(4),F(1,6),F('1.096'),F('.60'),F('1.28'))

def total():
    # All remaining inequalities use a single mass ratio variable r=rho.
    for l,h,d in [('1','1.5','1.237'),('1.5','4','1.28')]:
        D=F(d)
        for b in [0,F(1,2)]:
            for A,B in [(r,r),(r,1),(1,r)]:
                limit=(D+(D-F(25,36))*(F('.21')*r-F('.121')))*(1+b)*(A+B+1)
                value=(F('1.842')+F('1.8')*b)*A+(F('1.681')+b)*B+F('.509')/(r+1)**2+b
                check((limit-value)*(r+1)**2,l,h,2)
        for S in [3,9*(r*r+2)/(r+2)**2]:
            for v in [0,((4-r)/(4+r))**2]:
                P=18-(1+v)*S
                R=(1-v)*(1+F(2,3)*S)
                W=(2+F('1.14')*v)*(9-S)/2
                diff=F('1.01')*P-F('1.4423')*R-F('1.2600')*W*D
                check(diff*(r+2)**2*(4+r)**2,l,h,2)
    print('total ok')

if __name__=='__main__':
    total()
