"""Rigorous enclosures. Run with python3 (python-flint required), assertions on."""
from flint import arb, arb_series, ctx
if not __debug__:
    raise RuntimeError('enable assertions')
ctx.prec=150
ctx.cap=2
D=arb.pi()/180
def box(i,j,scale=1):
    return arb(i).union(arb(j))*D/scale

def two(t):
    b=90*D-t/2 if isinstance(t,arb) else -t/2+90*D
    p=b-t
    d=(-(b+p).cos()/(2*t.sin()+(b+p).sin())).atan()
    x=p-d
    y=p+d
    A=(p+x).sin()
    B=2*y.sin()*p.cos()
    C=(b+x).sin()
    E=(b+y).sin()
    det=A*E-B*C
    l=(E-B)/det
    r=(A-C)/det
    delta=2*(l*x.sin()+r*y.sin())
    Y=2*d.cos()-delta*x.cos()
    k=y.cos()/b.sin()
    return x,d,l,r,delta*(t/2).cos(),Y,det,2*(2*d.sin()+k)

def arc(t,x,full=False):
    b=90*D-t/2
    p=b-t
    d=arb(0) if full else (p-x).max(0)
    y=x+2*d
    a=b-(2*x.sin()*b.sin()).acos()
    delta=(2*d.cos()-1)/x.cos()
    X=b.cos()+b.sin()*((b-a)/2).tan()
    F=2*X-delta
    M=2*(a-y+2*d.sin()+a.cos()/b.sin())
    return F,d,y,a,delta,M

def rootbox(t,it=16,full=False):
    # Enclose the clipped root. If F(c) is ambiguous, keep
    # both possibilities by doing two separate bisections.
    out=[]
    for upper in [False,True]:
        lo=arb(0)
        hi=30*D
        for _ in range(it):
            mid=(lo+hi)/2
            f=arc(t,mid,full)[0]
            if (upper and not f<0) or (not upper and f>0):
                lo=mid
            else:
                hi=mid
        out.append(hi if upper else lo)
    return out[0].union(out[1])

def polygon(t):
    b=-t/2+90*D
    l=b-60*D
    shift=-t/5+4*D
    v=l+shift
    q=(l-shift/2).tan()
    X=b.cos()+q*b.sin()
    Y=b.sin()-q*b.cos()
    x=(1/(2*X)).acos()
    r=x.tan()+((v-x)/2).tan()
    length=2*(r+((X-r*x.sin())**2+(Y-r*x.cos())**2).sqrt())
    return x,v,length,length-2/l.cos()

def main():
    for i in range(962):
        x,v,length,gap=polygon(arb_series([box(i,i+1,100),1]))
        assert 0<x[0] and x[0]<v[0] and gap[1]>0,(i,gap)
    assert polygon(962*D/100)[3]<0
    print("Polygon shorter than V: 962 boxes passed")
    for n in [1,5,8,9,9.5,9.62]:
        print(n,"polygon length and difference from V",*[k.str(14) for k in polygon(arb(str(n))*D)[2:]])
    t=39*D/4
    print('9.75', (2/(30*D-t/2).cos()).str(18),(2*t.sin()/(30*D-t/2).cos()).str(18))
    for i in range(100):
        t=box(i,i+1,10)
        x=rootbox(t,16,True)
        F,d,y,a,delta,M=arc(t,x,True)
        assert x>16*D and a>x+t and a<38*D and arc(10*D,30*D,True)[0]<0
    print('Small angles: 100 boxes passed.')
    for n in [0,1,5,8,9,10,15,20,25]:
        t=n*D
        V=2/(30*D-t/2).cos()
        if n<=10:
            F,d,y,a,delta,U=arc(t,rootbox(t,95,True),True)
            if n:
                count=int(((a-y+t)/(2*t)).floor().unique_fmpz())
                assert (2*count-1)*t<a-y and (2*count+1)*t>a-y
                print(n,'chords per side and improved upper',count,(U-2*count*(t-2*(t/2).sin())).str(14))
            print(n,'normalized bounds, then V:',(U*(t/2).cos()).str(14),U.str(14),V.str(14))
        if n>=10:print(n,V.str(18),(V*t.sin()).str(18))
    for i in range(3000,3700):
        t=box(i,i+1,100)
        z=two(arb_series([t,1]))
        x,d,l,r,w,Y,det,M=z
        assert det[0]<0 and l[0]>0 and x[0]>0 and d[0]>0
        assert x[1]<0 and r[1]>0 and w[1]>0 and Y[1]<0, (i,z)
        assert M[0]<arb('2.09'), (i,M)
    assert two(36*D)[5]>1 and two(37*D)[5]<1
    print('Two slopes: 700 boxes passed. Y=1 has a unique root in (36,37).')
    for i in range(3600,6000):
        t=box(i,i+1,100)
        x=rootbox(t)
        F,d,y,a,delta,M=arc(t,x)
        assert x>27*D and d<9*D and a>0
        assert M<(arb('2.09') if i<4500 else arb('2.06')),(i,M)
        if i>=3700 and i<4200: assert a>y,(i,a,y)
        if i>=4200: assert 90*D-3*t/2<x
        if i<4200: assert delta*(t/2).cos()>1 and arc(t,30*D)[0]<0
    print('Arc: 2400 boxes passed.')
    for start,end,pct,bound in [(36,45,34,'2.09'),(45,60,15,'2.06')]:
        r=arb(pct)/100
        s=1-r
        B=(90-arb(end)/4)*D
        q=B-end*D
        h=2/arb(bound)
        assert r*r+s*s+2*r*s*(start*D).cos()<h*h
        assert 4*r*r*q.cos()**2+s*s+4*r*s*q.cos()*B.cos()<h*h
        assert 2*r*q.cos()+2*s*B.cos()<h
    for angle,bound in [(45,'2.09'),(30,'2.06')]:
        assert 5+4*(angle*D).cos()<(6/arb(bound))**2
    print('Short gaps and good vertical: passed.')
    for fun,left,right in [(lambda t:two(t)[5]-1,36,37),
                            (lambda t:-arc(t,90*D-3*t/2)[0],40,41),
                            (lambda t:-arc(t,30*D)[0],45,46)]:
        lo=left*D
        hi=right*D
        assert fun(lo)>0 and fun(hi)<0
        for _ in range(80):
            mid=(lo+hi)/2
            f=fun(mid)
            if f>0:lo=mid
            else:
                assert f<0
                hi=mid
        print('transition degrees',lo.union(hi)/D)
    for n in [30,31,33,35,36,37,38,39,40,41,42,44,45,46,50,55,60]:
        t=n*D
        M=two(t)[-1] if n<=36 else arc(t,rootbox(t,95))[-1]
        print(n,M.str(18), (M*t.sin()).str(18))
if __name__=='__main__':main()
