from fractions import Fraction as F
from math import isqrt
from prior import ps
Q=10**30
def log(n):
    def series(a,b):
        t=F(a-b,a+b)
        return sum(2*t**i/i for i in range(1,81,2))
    j=n.bit_length()-1
    return int(Q*(j*series(2,1)+series(n,1<<j)))
def exp(x):
    t=y=F(1)
    for i in range(1,101):
        t*=x/i
        y+=t
    return y
def up(x,y):return -(-x//y)
def checks():
    V=D=C=E=Q
    with open('initial.txt','w') as f:
        for p in ps:
            a=isqrt((9125**2*Q**3)//(10000**2*D))
            b=isqrt((9125**2*Q**3)//(10000**2*V))+1
            V=V*(p-2)//p;D=up(D*(p-2),p)
            C=C*p*(p-2)//(p-1)**2; E=up(E*p*(p-2),(p-1)**2)
            h=isqrt((9125**2*Q**3)//(10000**2*V))+1
            l=log(p) if p<110 else 0
            # speed up the other logarithms with fixed point
            if not l:
                j=p.bit_length()-1
                x=(p-2**j)*Q//(p+2**j)
                t=x;l=j*log2
                for i in range(1,81,2):
                    l+=2*t//i
                    t=t*x*x//Q**2
            if p==3:log2=log(2)
            assert l+10**6<=a+({3:187,5:30}.get(p,0))*Q//1000,(p,l,a)
            if h>=54*Q//10: assert p>=199 and 100*l>=97*h
            if h>=10*Q:assert 1000*l>=997*h,(p,l,h)
            if h>=11*Q:assert p>=59000 and 1000*l>=999*h,(p,l,h)
            if p<=101:print(p,up(l+10**6,10**21),a//10**21,up(b,10**21),file=f)
    assert C*10**7>6601618*Q and E*10**7<6601625*Q
    print('C bounds in 1e-9:', C//10**21,up(E,10**21))
    # H_n-log(n)-gamma between 0 and 1/n
    n=1000000
    z=sum(Q//i for i in range(1,n+1))-log(n)
    assert 178107*Q//100000<exp(F(z-Q//n-2,Q))*Q<exp(F(z+n,Q))*Q<Q*F(178108,100000)-1
    c=F(9125,10000)
    assert (c*F(178107,100000)/F(100008,100000))**2>4*F(6601625,10**7)
    assert (c*F(178108,100000)*F(10006,10000)*F(999,1000))**2<4*F(6601618,10**7)*F(99998,100000)
    assert log(4000000000)>22*Q and 2*Q*10000<316*6*log(100000)
    assert exp(F(7,10))>2 and exp(F(18,10))>6 and exp(F(1))<F(271829,100000)-F(1,10**10)
    assert 8040*log(101)-8040*(log(100)+2)>F(319,4)*Q
    print('elementary comparisons passed')
if __name__=='__main__':checks()

def constants():
    # Every decimal here denotes a rational.
    assert 2*F(11,10)/3**12 < F(5,10**6)
    assert exp(F(64,10))>600 and 3*F(30,600)**12<F(1,10**10)
    assert F(62,exp(F(21))) < F(1,10**6)
    assert exp(F(32))>10**13
    assert F('7.25')**2*(1-F(2,59000))>F('7.2498')**2
    assert exp(F('10.989'))>59000 and exp(F('5.3'))>199
    assert F('0.841')/22**3<F('0.00008')
    assert log(95000)>11*Q and 2*10000<308*6*11
    assert F('1.4')*F('.6')**2/F('.97')**2<F('.54')
    L=F(11)
    first=F('.54')*F('7.32')*F('5.3')/197
    second=F('.54')*F('3.1')*(F('5.3')**2+2*F('5.3')+2)/198/L
    last=F('2.2')*8*7*L/59000
    other=F('4.4')*L**3/F('.9125')**2*(F(1,58999)+6/exp(F('2.07')*L))
    assert first+second+last+other<F('.37')
    print('loss terms rounded up in millionths:',*(up(x.numerator*10**6,x.denominator) for x in (first,second,last,other)))
if __name__=='__main__':constants()
