from round1.verify import I,S,root,conv,sq,atan_small
import numpy as np
import json, itertools
drows=json.load(open("dweights.json"))
assert all(min(x[:-1])>=0 for block in drows for x in block)
def aux(k,L,which):
    r=1/k;R=r+k;c=1/root(1+k*k);s=k*c
    C=root((1+c)/2);F=s/(2*C)
    n=(1000*k.l//S-520)//2;f=(1000*k-520-2*n)/2
    assert f.l>=0 and f.h<=S
    for idx in which:
        p,q,A,B,U,V,J,T=[(a+(b-a)*f)/10**7 for a,b in zip(drows[n][idx],drows[n+1][idx])]
        W=p+q+A+B+U+V+J
        left=[(U*F/s,U*C/s),(p,p*r),(J/s,J/c),(B/c,0),
              (V*C/c,-V*F/c),(q,-q*k),(A/c,-A/s),(R*U*F,-R*U*C),(0,-T)]
        right=[(R*V*F,R*V*C),(B/c,B/s),(p,p*k),(U*C/c,U*F/c),
               (A/c+J/s,0),(q,-q*r),(V*F/s,-V*C/s),(0,T-R*p-B/s-J/c)]
        for side,(arr,cut) in enumerate([(left,idx//3),(right,idx%3)]):
            for i in range(len(arr)):
                x=y=0
                for j in range(i,len(arr)):
                    x+=arr[j][0];y+=arr[j][1]
                    if j<len(arr)-1 and i<cut:continue
                    if j==len(arr)-1 and cut<2 and i>cut:continue
                    assert (x*x+y*y)*L*L<W*W,('aux',idx,side,i,j,k)
def system(k,z,jac=False):
    r=1/k;R=r+k;c=1/root(1+k*k);s=k*c
    G,l,A,B,p,h,D,m,n,y=z
    g=root(1-G*G);L=root(1-l*l);a=root(1-A*A);b=root(1-B*B)
    x=h*G/g
    if not jac:
        return [B-k*(b-a),L-G-p-A,l-r*p-k*(A-B)+b-a+g,l-a+k*p+r*G,
                x+y*L+r*(h-y*l)-c,y*L+r*h+k*(h-y*l)-1,
                -k*h+s*a-m*A-y*L,-k*D+s*A+m*a+y*l,
                -D-k*h+s*b+n*B,h-k*D+s*B-n*b]
    return [[0,0,-k*A/a,1+k*B/b,0,0,0,0,0,0],
            [-1,-l/L,-1,0,-1,0,0,0,0,0],
            [-G/g,1,-k+A/a,k-B/b,-r,0,0,0,0,0],
            [r,1,A/a,0,k,0,0,0,0,0],
            [h/(g*g*g),-y*(l/L+r),0,0,0,G/g+r,0,0,0,L-r*l],
            [0,-y*(l/L+k),0,0,0,R,0,0,0,L-k*l],
            [0,y*l/L,-s*A/a-m,0,0,-k,0,-A,0,-L],
            [0,y,s-m*A/a,0,0,0,-k,a,0,l],
            [0,0,0,n-s*B/b,0,-k,-1,0,B,0],
            [0,0,0,s+n*B/b,0,1,-k,0,-b,0]]
def enclose(k):
    t=(k.l+k.h)/(2*S)
    z=np.array([.30,.13,.15,.005,.54,.30,.31,.06,.14,.30])
    for i in range(7):
        z-=np.linalg.solve(system(t,z,True),system(t,z))
    M=[[I(round(v*S)) for v in row] for row in np.linalg.inv(system(t,z,True))]
    y=[I(round(v*S)) for v in z]
    rad=(k.h-k.l)*25+10000
    box=[v+I(-rad,rad) for v in y]
    F=system(k,y);J=list(zip(*system(k,box,True)))
    out=[]
    for i,row in enumerate(M):
        err=0
        for j,col in enumerate(J):
            a=sum(u*v for u,v in zip(row,col))-int(i==j)
            err+=max(-a.l,a.h)
        assert 2*err<S
        disp=-sum(u*v for u,v in zip(row,F))+I(-err,err)*I(rad)
        assert max(-disp.l,disp.h)<rad
        out.append(y[i]+disp)
    if k.l>=556*S//1000:
        G,l,A,B,p,h,D,m,n,Y=out
        r=1/k;c=1/root(1+k*k)
        a=root(1-A*A);b=root(1-B*B)
        K=[a-b,0,r*r*p-A+B,p-r*r*G,-r*r*(h-Y*l)+k*c*c*c,
           (1-r*r)*h-Y*l,-h+c*c*c*a,-D+c*c*c*A,-h+c*c*c*b,-D+c*c*c*B]
        target=[-sum(u*v for u,v in zip(row,K)) for row in M]
        for i,row in enumerate(M):
            err=conv(0)
            for j,col in enumerate(J):
                err+=(int(i==j)-sum(u*v for u,v in zip(row,col)))*I(-10*S,10*S)
            target[i]+=err
            assert -10<target[i]<10
        dG,dl,dA,dB,dp=target[:5]
        assert dp+c*dG-k*c*c*c*G+c*c*c*atan_small((b*A-B*a)/(A*B+a*b))+k*c*(dA/a-dB/b)>conv(2)/5
    return out
def cap(k):
    r=1/k;R=r+k;c=1/root(1+k*k);s=k*c
    G,l,A,B,p,h,D,m,n,y=enclose(k)
    g=root(1-G*G);L=root(1-l*l);a=root(1-A*A);b=root(1-B*B)
    x=h*G/g;W=x+D
    assert 0<B<A<G<s and 0<l<s and h>y*l and n>0 and m>0 and p>0 and D>0 and y>0
    assert g*(A*c-a*s)+G*(a*c+A*s)<0 # g_angle+a_angle+t > pi
    gap=atan_small((b*A-B*a)/(A*B+a*b))
    val=p+c*G+s*gap
    assert 0<val<1
    # left N band
    Y=k*(A-B)-(b-a)
    assert (G+A)*(G+A)+sq(Y-g)<1 and c+gap/2<1 and Y>0
    assert sq(G+A)+sq(Y)<1
    # right suffixes, and intervals without down
    assert sq(p+A)+sq(p*k-a)<1 and b>k*A
    assert sq(p+A)+sq(p*k+b-a)<1 and k*A<p*k
    pts=[(0,0),(x,h),(x+y*L,h-y*l),(W,0)]
    def check(C,F):
        def score(U,V):return max((U*i+V*j).l for i,j in pts)
        return score(C+k*F,k*C-F)+score(-C+r*F,r*C+F)+score(-R*F,-R*C)>S
    for i,(C,F) in enumerate([(-conv(1),conv(0)),(G,-g),(L,l),(A,a),(B,b)]):
        if i!=0:assert check(-C,-F),('N',i,k)
        if i not in (0,3,4):assert check(c*C-s*F,s*C+c*F),('Q',i,k)
        if i!=0:assert check(s*C+c*F,s*F-c*C),('P',i,k)
    for kind in range(2):
        scores=[]
        for C,F in [(A,a),(B,b)]:
            U,V=[(-C,-F),(s*C+c*F,s*F-c*C)][kind]
            scores.append([[(X*i+Y*j).l for i,j in pts] for X,Y in [(U+k*V,k*U-V),(-U+r*V,r*U+V),(-R*V,-R*U)]])
        assert any(all(sum(row[i] for row,i in zip(rows,choice))>S for rows in scores)
                   for choice in itertools.product(range(4),repeat=3)),('arc',k)
    # P at bottom normal t+pi/2
    assert D/s+h/c>1
    return val
def zig(k):
    r=1/k;R=r+k;c=1/root(1+k*k);s=k*c
    y=1-c
    def fn(z):
        m=1-r*z-2*y
        v=root(y*y+z*z);w=root(m*m+z*z)
        return (2*z/v+(z-r*m)/w),m,v,w,z/w,m/w,z/v,y/v
    l=130*S//1000;u=145*S//1000
    assert fn(I(l))[0]<0<fn(I(u))[0]
    for i in range(48):
        a=(u+l)//2;f=fn(I(a))[0]
        if f>0:l,u=l,a
        elif f<0:l,u=a,u
        else:
            pad=1000
            while not(fn(I(a-pad))[0]<0<fn(I(a+pad))[0]):pad*=2
            l,u=a-pad,a+pad;break
    z=I(l,u)
    _,m,v,w,sa,ca,sb,cb=fn(z)
    X=m+2*y
    assert m>0 and sa<s<sb<c and X>s and (X-y)*R*sb+v>1
    assert (X-y)*R*(s*cb+c*sb)>1 and (X-y)*cb+v>s
    H=ca-cb;P=cb-H;E=sb-r*P
    assert P>0 and H>0 and -sa<sb-r*H<sa
    T=sa+sb-r*H;L=P+2*c*H
    assert 0<L<1
    # standard
    if E.l<=0:
        p=P+E/R;q=-E/R
        assert p>0 and T>0 and p>q and 2*(cb-k*sb)>q*(1+k*k)
        left=[(p,r*p),(H,0),(q,-k*q),(H,-r*H),(0,-T)]
        right=[(H,r*H),(p,k*p),(H,0),(q,-r*q),(0,-R*(p-q))]
        for side,arr in enumerate([left,right]):
            for i in range(5):
                x=y1=0
                for j in range(i,5):
                    x+=arr[j][0];y1+=arr[j][1]
                    if not side and (j==4 or (i==0 and j>=1)):continue
                    if side and ((i==0 and j<4) or (j==4 and i<=1)):continue
                    assert x*x+y1*y1<1,('ord',side,i,j,k)
    if E.h>=0:
        E=I(max(0,E.l),E.h)
        # angle alpha from 0 to atan(.015)
        for index in range(3):
            f=I(index*S//200,(index+1)*S//200)
            U=conv(1)/5;M=(E+U)*f;d=E*f;B=H-d
            A=H+9*M/20;J=T+3*M/20;Z=R*P+r*B-J
            assert A>k*(E+U) and B>0 and Z>0 and J>0 and 9*(E+U)/20>E
            left=[(U*f,U),(d,E),(P,r*P),(B,0),(A-k*(E+U),-r*A+E+U),
                  (k*(E+U)-M,-E-U-k*M),(0,-J)]
            right=[(B,r*B),(P,k*P),(k*(E+U),k*M),(A-k*(E+U),0),(0,-Z)]
            # critical left pre and post, right suffix
            assert 2*ca*11/20>2*sa*(k+r*9/20+conv(3)/20)+M*(sq(conv(11)/20)+sq(k+r*9/20+conv(3)/20))
            assert 2*sb*(k+conv(3)/20)>2*cb*9/20+M*(sq(conv(9)/20)+sq(k+conv(3)/20+1))
            assert sb>(k+conv(3)/20)*M+r*d
            for side,arr in enumerate([left,right]):
                for i in range(len(arr)):
                    x=y1=0
                    for j in range(i,len(arr)):
                        x+=arr[j][0];y1+=arr[j][1]
                        if not side:
                            if i==0 and j<6:continue
                            if j==6 and i>=1:continue
                            if j==3 and i<=2:continue
                        if side and ((i==0 and j<4) or (j==4 and i==1)):continue
                        assert x*x+y1*y1<1,('mod',side,i,j,k,x,y1)
    assert 2*k*c*c*c*(cb-ca)+ca*z*r*r<conv(2)/5
    return L
late=json.load(open('lateweights.json'))
def last(k,L):
    j=1000*k.l//S-556;f=1000*k-556-j
    assert f.l>=0 and f.h<=S
    p,q,a,b,w,T=[(v+(u-v)*f)/10**7 for v,u in zip(late[j],late[j+1])]
    assert q.l==q.h==a.l==a.h==0 and p>0 and b>0 and w>0
    r=1/k;R=r+k;c=1/root(1+k*k);s=c*k
    d=conv(3)/200;C=1/root(1+d*d)
    left=[(w*d*C/s,w*C/s),(p,p*r),(b/c,0),(R*w*C*(s-d*c),-R*w*C*(c+d*s)),(0,-T)]
    right=[(b/c,b/s),(p,p*k),(w*C/c,w*d*C/c),(0,T-R*p-b/s)]
    for side,arr in enumerate([left,right]):
        for i in range(len(arr)):
            x=y=0
            for j in range(i,len(arr)):
                x+=arr[j][0];y+=arr[j][1]
                if j<len(arr)-1 and i==0:continue
                if j==4 and i>1:continue
                assert (x*x+y*y)*L*L<sq(p+b+w)
def run(l,u):
    k=I(l,u)
    try:
        V=cap(k)
        if u<=556*S//1000:
            aux(k,V,range(8))
        else:
            W=zig(k);last(k,W)
            aux(k,W,[0,1,3,4,5,6,7])
        return 1
    except (AssertionError,ValueError):
        if u-l<=S//10**7:raise
        m=(l+u)//2
        return run(l,m)+run(m,u)
