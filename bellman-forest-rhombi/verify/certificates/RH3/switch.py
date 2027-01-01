from complete import *
def gap(a,t):
    return t-2*a-(1/(2*top(a,t)[0])).acos()
def wide(a,t):
    X,Y=top(a,t)
    h=gap(a,t)
    H=(t-(a+h)/2).cos()/((a+h)/2).cos()
    J=(t-(a+h)/2).sin()/((a+h)/2).cos()
    return ((H-2*X)**2+J**2).sqrt()+((X-H)**2+(Y-J)**2).sqrt()
def predictor(a):
    return D*(arb('30.219296')-arb('.647')*(a/D-arb('5.96')))
def wroot(a):
    m=predictor(a.mid())
    h=D/100
    P=m+arb(0,h+abs(a-a.mid()))
    for i in range(5):
        r=wide(a,jet(P))[2]*2
        assert r>0
        q=wide(jet(a),jet(m))[2]-wide(a,jet(m))[2]-wide(jet(a),m)[2]
        Z=m-(wide(a.mid(),jet(m))[1]+q*(a-a.mid()))/r
        if not i:assert abs(Z-m)<h-abs(a-a.mid()),(a/D,(Z-m)/D)
        P=Z
        m=P.mid()
    return P
def test(a):
    v=fix(a)
    t=wroot(a)
    fprime=-base(jet(a),v)[1]/base(a,jet(v))[1]
    cross=wide(jet(a),jet(v))[2]-wide(jet(a),v)[2]-wide(a,jet(v))[2]
    assert cross+2*wide(a,jet(v))[2]*fprime>0
    p=v.union(t)
    X,Y=top(a,p)
    h=gap(a,p)
    H=(p-(a+h)/2).cos()/((a+h)/2).cos()
    J=(p-(a+h)/2).sin()/((a+h)/2).cos()
    assert X<H<2*X and Y>J>0 and p>3*a+h and p+2*a<90*D-a/2
    for j in subdiv(v,t,5):assert gap(a,jet(j))[1]>0 and wide(a,jet(j))[2]>0
if __name__=='__main__':
    for i in range(59000,60000):
        a=D*arb(2*i+1,1)/20000
        test(a)
    for s in ['5.9','5.95','5.96','5.96231165','5.96231166','6']:
        a=arb(s)*D
        v=fix(a)
        t=wroot(a)
        if s=='5.96231165':assert wide(a,jet(v))[1]<0
        if s=='5.96231166':assert wide(a,jet(v))[1]>0
        print(s,*[j.str(13) for j in (wide(a,jet(v))[1],t/D,gap(a,t)/D,2*wide(a,t))])
