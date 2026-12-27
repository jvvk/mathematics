"""Extension of the phase and total checks, with the same positive polynomial routine."""
from grid_limits import phase, check, F,r
from itertools import product
def projection(q,t,T,k,D):
    H=F('1.4')
    w=F('.78')
    p=k*t/(2-t)
    for b,l,h in [(r**3/2,F(0),F(1)),(r**3/2,F(1),F('1.18')),(F(9,11),F('1.178'),F('1.5'))]:
        for alt in [0,1]:
            E=(1-(1+b)*(k-p))*(1-alt)
            B=(2*H+1/H**2)/3+(b if l==0 else b/r**2)+2*E*w*T/3
            C=E*t*T*T/(3*w*w)+(b+(1+b)*(k+p))*(F(1,2) if l==0 else 2*t*T*T/r**2) if not alt else (1+b)*(1+2*p)
            L=T*T/(3*H**2)+E/(3*w**2)+2*p*(1+b)*T*T/(F('.98') if l==0 else r**2)
            for a,z in product([1,q,1/q],repeat=2):
                if max(1,a,z)/min(1,a,z)>q:continue
                limit=D*(1+b)*(1+a+z)-B*a-C*z-2*E*w/3
                phase(b,L,limit,l,h,F('.55'))
    print('projected',D,'ok')
projection(F('1.8'),F('.21'),F('1.126'),F('.55'),F('1.237'))
projection(F(3),F(1,6),F('1.096'),F('.55'),F('1.28'))
phase(r**3/2,F('.739'),F('1.295')+F('.9')*r**3,F(0),F(1),F('.575'))

def total(l,h,Q,side):
    x=r
    z=x*x
    y=x*x/(x+1)**2 if side==0 else (x-1)**2
    v=((1-y)/(1+y))**2
    s=9*(z*z+2)/(z+2)**2
    if Q==1:
        D=F('1.237')+F('.05')*(z-1)
        lower=F('.8')*y-F('.107')
        small=F('.45')
    elif Q==2:
        D=F('1.284')+F('.025')*(z-F('1.8'))
        lower=F('.87')*y-F('.132')
        small=F('.408')
    else:
        D=F('1.34')
        lower=F('1.1')*y-F('.237')
        small=F(25,36)
    for b in [0,F(1,2)]:
        for A,B in [(z,z),(z,1),(1,z)]:
            limit=(D+(D-small)*lower)*(1+b)*(A+B+1)
            value=((F('1.835') if Q==2 else F('1.842'))+F('1.8')*b)*A+((F('1.665') if Q==2 else F('1.681'))+b)*B+F('.509')/(z+1)**2+b
            check((limit-value)*(z+1)**2*(x+1)**2,l,h,3)
    check((27-(2*z+1)*(1+1/y))*(x**2 if side==0 else (x-1)**2),l,h,3)
    for S in [3,s]:
        for a in [0,v]:
            P=18-(1+a)*S
            R=(1-a)*(3+F('.62')*(S-3))
            W=(2+F('1.14')*a)*(9-S)/2
            diff=F('1.01')*P-F('1.4423')*R-F('1.26')*W*D
            den=(z+2)**2*((x*x+(x+1)**2)**2 if side==0 else (1+(x-1)**2)**2)
            check(diff*den,l,h,3)
            check((P-F('13.49'))*den,l,h,3)
    print('cone total',l,h,'ok')
total('1','1.342',1,0)
total('1.341','1.619',2,0)
total('1.618','1.733',2,1)
total('1.732','2',3,1)
