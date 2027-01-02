if not __debug__: raise SystemExit("run without -O: assertions are part of the proof")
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
    assert 8840*log(101)-8840*(log(100)+2)>F("87.7")*Q
    assert exp(F('7.95'))>2800 and F(2,2800)/F('15.9')<F('.00009')
    assert 1/(1-F('0.00008'))<F('1.00009')
    assert (c*F('1.78108')*F('1.00009')*F('.9997'))**2<4*F('.6601618')*F('.99998')
    assert F(25,24)**500>5000000 and 5**10>5000000 and 3**100>5000000
    assert 5000000**499>(4000000)**500
    assert (8840+140)*500<499*(8840+160) and 2*(8840+140)<38*499
    assert (F('7.25')+F('2.1')/12)*500/499<F('7.45')
    assert F('14.50')/499<F('.03') and F('2.1')*(1+F(2,499))<F('2.11')
    assert F('1.000005') <= F('1.00001')*((1-F(1,10**13))*(1-F(60,10**12)))**2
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
    assert F('1.405')*F('.61')**2/F('.97')**2<F('.56')
    assert log(1000)>6*Q and log(36000)>10*Q
    assert F('0.0031')*F('0.9125')**2*F('7.24')**2/(4*F('2.4')*F('2.22'))>F(1,160)
    L=F(11)
    first=F('.56')*F('7.45')*F('5.3')/197
    second=F('.56')*F('3.1')*(F('5.3')**2+2*F('5.3')+2)/197/L/2
    last=F('2.22')*8*7*L/59000
    lift=F('2.22')*16*L/58999
    tail=F('4.44')*L**3/F('.9125')**2*(1/(exp(2*L)-1)+6/exp(F('2.04')*L))
    shared=F('2.22')*L**3/F('.9125')**2*(1/exp(5*L)+6/exp(7*L))
    other=lift+tail+shared
    assert first+second+last+other<F('.170')
    print('loss terms rounded up in millionths:',*(up(x.numerator*10**6,x.denominator) for x in (first,second,last,lift,tail,shared)))
if __name__=='__main__':constants()
if __name__=='__main__':
    from math import comb, factorial
    peak=F(6*sum((-1)**j*comb(12,j)*(6-j)**11 for j in range(6)),factorial(11))
    assert peak<F('2.4')
    print("scaled kernel maximum",peak)
    assert 7**8>5000000
    assert log(10)*10>23*Q
    assert F(".56")*2*F("1.08")*199/197<F("1.23")
    assert F("1.23")*F(".15")**2<F(".028")
    assert exp(F(".85")*15)>144000
    assert F("4.44")*15**2*7/F(".9125")**2<36*exp(F(60))
    assert F("1.405")>4-F("13.5")/F("5.2")
    assert F(".999")>F("7.45")/8 and F(".97")*F(".155")>F("7.45")/50
    print("disjointness and size comparisons passed")
    assert F("2.22")>5-F("14.5")/F("5.2")
