from round1.verify import I, S, conv, root, sq, atan_small
import json
weights=json.load(open('weights.json'))
assert all(len(row)==11 and min(row[:10])>=0 for block in weights for row in block)
def pos(x):
    if isinstance(x,I):return I(max(0,x.l),max(0,x.h))
    return max(0,x)
def param(k,h):
    r=1/k;R=r+k;c=1/root(1+k*k);s=k*c
    sa=2*h/(1+h*h);ca=(1-h*h)/(1+h*h)
    sb=(r*ca-sa)/2;cb=root(1-sb*sb)
    sw=pos(sb*c-cb*s);cw=root(1-sw*sw)
    j=sw/(1+cw);sd=sb-2*c*sw;cd=cb+2*s*sw
    z=(1+(k*sb+1-2*cw)/cb)/R
    X=1-r*z;y=(k-h)/R
    f=(k-sd-j*cd)/cb/R
    return z*ca-(X-2*y)*sa,sa,ca,sb,cb,sd,cd,z,X,y,f,j
def solve(k):
    l=.125;u=.18
    for i in range(40):
        m=(l+u)/2
        if param((k.l+k.h)/(2*S),m)[0]>0:l=m
        else:u=m
    pad=k.h-k.l+100
    while True:
        a=I(int(l*S)-pad);b=I(int(u*S)+pad)
        assert 8*a>1 and 50*b<9
        if param(k,a)[0]>0>param(k,b)[0]:return I(a.l,b.h)
        pad*=2
def check(k,idx,L):
    # units per 10^7
    r=1/k;R=r+k;c=1/root(1+k*k);s=c*k
    n=(k.l*1000//S-577)//5
    t=(1000*k-(577+5*n))/5
    assert t.l>=0 and t.h<=S
    p,q,A,B,U,V,J,Z,D,E,T=[(a+(b-a)*t)/10**7 for a,b in zip(weights[n][idx],weights[n+1][idx])]
    W=p+q+A+B+U+V+J+Z+D+E
    C=root((1+c)/2);F=s/(2*C)
    G=root((1+C)/2);H=F/(2*G)
    M=root((1+G)/2);N=H/(2*M)
    cd=25/root(conv(626));sd=cd/25
    su=s*cd-c*sd;cu=c*cd+s*sd
    left=[(Z*sd/s,Z*cd/s),(U*F/s,U*C/s),(p,p*r),(J/s,J/c),(B/c,0),
          (E*M/c,-E*N/c),(D*G/c,-D*H/c),(V*C/c,-V*F/c),(q,-q*k),
          (A/c,-A/s),(R*Z*su,-R*Z*cu),(R*U*F,-R*U*C),(0,-T)]
    right=[(R*V*F,R*V*C),(R*D*(s*G-c*H),R*D*(c*G+s*H)),
           (R*E*(s*M-c*N),R*E*(c*M+s*N)),(B/c,B/s),(p,p*k),
           (U*C/c,U*F/c),(Z*cd/c,Z*sd/c),(A/c+J/s,0),(q,-q*r),
           (V*F/s,-V*C/s),(D*H/s,-D*G/s),(E*N/s,-E*M/s),(0,T-R*p-B/s-J/c)]
    bound=(W/L).l**2
    for arr,(late,early) in [(left, ([(3,13)]*3+[(1,2)]+[(0,2)]*4)[idx]),
                     (right,[(0,0),(1,3),(4,13),(0,13),(0,0),(1,1),(2,2),(3,3)][idx])]:
        for i in range(13):
            x=y=conv(0)
            for j in range(i,13):
                x+=arr[j][0];y+=arr[j][1]
                if (j<12 and i<late) or (j==12 and i>early):continue
                assert max(-x.l,x.h)**2+max(-y.l,y.h)**2<bound,(idx,arr is right,i,j,k)
def part(x):
    x=conv(x)
    return I(min(0,x.l),max(0,x.h))
def other(arr,atoms,side,late):
    for i in range(len(arr)):
        for j in range(i,len(arr)):
            if i<=atoms[0] and j>=atoms[1]:continue
            if not side and j==len(arr)-1:continue
            if side and i<late and j<len(arr)-1:continue
            x=y=0
            for n in range(i,j+1):
                X,Y=arr[n]
                if n in (0,3,6) and n in (i,j):X,Y=part(X),part(Y)
                x+=X;y+=Y
            assert x*x+y*y<1,('partial',side,i,j,x,y)
def sharp(k,sa,ca,sb,cb,sd,cd,move=None):
    r=1/k;R=k+r;c=1/root(1+k*k);s=c*k
    B=sb;C=cb;D=sd;E=cd
    T=2*sa
    H=cd-cb
    Qx=0;Qy=r*H
    if move:
        sl=move;cl=root(1-sl*sl)
        sh=pos((sb*c-cb*s)*cl+(cb*c+sb*s)*sl)
        ch=root(1-sh*sh)
        su=s*cl-c*sl;cu=c*cl+s*sl
        sd=sb-2*cu*sh;cd=cb+2*su*sh
        H=cd-cb
        Qx=2*c*sl*sh;Qy=2*c*cl*sh
        delta=4*sl*sh/5
        T+=delta
        B=sb-delta;C=root(1-B*B)
        sw=pos(B*c-C*s)
        D=B-2*c*sw;E=C+2*s*sw
        assert 0<sa<sd and sa<D and Qy<2*sa
        assert cb>sb and 2*c*cb>sb+2*(Qx+delta)
        assert sb<k and ((k*B+C-1)/C)*4/5>sh*102/100
        assert sh*10<1
    K=E-C
    def bands(sv,cv):
        i=(sv-sa)/R;j=(ca-cv)/R
        return (i-r*j,r*i+j),(i+k*j,k*i-j),(R*j,R*i)
    U,V,F=bands(sd,cd)
    u,v,f=bands(D,E)
    q=(2*sa-Qy)/R
    p=ca-q-(sb-sa+k*(ca-cb)+B-sa+k*(ca-C))/R
    Z=R*p+r*K-T
    assert p>0 and q>0 and Z>0 and U[1]<sa
    left=[U,(p,r*p),(K,0),(v[0],-v[1]),(q,-k*q),(H,-r*H),(F[0],-F[1]),(0,-T)]
    # N atom at t-l is (H,-cot(t-l)*H)
    if move:left[5]=(H,-2*cu*sh)
    right=[f,(K,r*K),(p,k*p),V,(H,0),(q,-r*q),(u[0],-u[1]),(0,-Z)]
    # P_{t-l} with weight 2sh/R
    if move:right[4]=(2*s*cl*sh,2*s*sl*sh)
    late=2 if k.h<=615*S//1000 else 0
    other(left,(1,4),0,0)
    if not late and k.h<=652*S//1000:
        C2=root((1+c)/2);G=root((1+C2)/2);J=s/(4*C2*G)
        right[0]=(pos(c*G+s*J-E),pos(D-s*G+c*J))
    other(right,(2,5),1,late)
    if late:assert Z+u[1]<2*B
    elif k.h<=652*S//1000:
        C2=root((1+c)/2);G=root((1+C2)/2)
        assert Z+u[1]<2*D
        assert Z+u[1]<2*(s*G-c*s/(4*C2*G))
    else:assert Z+u[1]<2*sa
    return p+q
def test(k,aux=True):
    r=1/k;R=r+k;c=1/root(1+k*k);s=c*k
    h=solve(k)
    _,sa,ca,sb,cb,sd,cd,z,X,y,f,j=param(k,h)
    # implicit derivatives in a,k.  R*z = 1 + (k*sb+1-2*cw)/cb
    sw=pos(sb*c-cb*s)
    zb=(k-sb+2*(cb*sw+sb*(1-root(1-sw*sw))))/(R*cb*cb)
    zk=((sb-2*sw*c*c)/cb-z*(1-r*r))/R
    ba=-(r*sa+ca)/(2*cb);bk=-r*r*ca/(2*cb)
    ya=-(1+h*h)/(2*R);yk=(1-y*(1-r*r))/R
    fa=zb*ba*(ca/sa+r)-z/(sa*sa)+2*ya
    fk=(zk+zb*bk)*(ca/sa+r)-z*r*r+2*yk
    da=fk/(-fa);db=bk+ba*da
    assert db<0 and 2*c*c>da+db
    if k.l<578*S//1000:assert sb>s
    else:assert sd>sa
    assert f>0 and z>0 and X>2*y and sb<c and sb>sa
    assert sa<s
    assert ((X-z)/c+(X-y)/s+R*f*(sb*(c-s)-cb*(s+c)))>root(conv(2))
    assert (X-z)*(r+1)>c*root(conv(2)) and X>s
    P=sharp(k,sa,ca,sb,cb,sd,cd)
    L=P+2*(c*(cd-cb)+atan_small((sd*ca-cd*sa)/(ca*cd+sd*sa))/R)
    assert 0<L<1
    Z=r*(1-c)
    assert Z*(r*r+9)>r and sq(1-r*Z)+9*Z*Z>L*L
    if aux:
        for idx in range(8 if k.h<=615*S//1000 else 6 if k.h<=652*S//1000 else 4):
            check(k,idx,L)
    gap=sb*c-cb*s
    if gap.l<=S//25 and gap.h>=-S//25:
        assert k.l>=652*S//1000
        for i in range(4):sharp(k,sa,ca,sb,cb,sd,cd,I(i*S//100,(i+1)*S//100))
    return L
