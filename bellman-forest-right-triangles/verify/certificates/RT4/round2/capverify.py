from round1.verify import I,S,conv,root,atan_small
import json, itertools
data=json.load(open("capweights.json"))
def fun(k,h):
    r=1/k;R=r+k;c=1/root(1+k*k);s=k*c
    x=(1-R*h)/2;w=c-1+k*h;D=c-r*h
    X=1-r*h;Y=s-h
    m=root(X*X+Y*Y-s*s)
    ca=(s*Y-m*X)/(X*X+Y*Y);sa=(s*X+m*Y)/(X*X+Y*Y)
    X=D+k*h;Y=s-2*h
    n=c-R*h
    cb=(s*Y+n*X)/(X*X+Y*Y);sb=(s*X-n*Y)/(X*X+Y*Y)
    p=0.5-ca if type(k)==float else conv(1)/2-ca
    A=cb-k*(sb-sa)
    return R*p+r*A+k*(ca-cb)-sb,x,w,D,m,n,ca,sa,cb,sb,p,A
def solve(k):
    l=.25;u=.33;mid=(k.l+k.h)/(2*S)
    for i in range(41):
        m=(l+u)/2
        try:v=fun(mid,m)[0]
        except ValueError:v=-1
        if v>0:l=m
        else:u=m
    pad=k.h-k.l+100
    for i in range(14):
        a=I(int(l*S)-pad);b=I(int(u*S)+pad)
        if fun(k,a)[0]>0>fun(k,b)[0]:return I(a.l,b.l)
        pad*=2
    raise AssertionError
def early(k,L):
    r=1/k;R=k+r
    j=(k.l*1000//S-495)//5;f=(k*1000-495-5*j)/5
    assert f.l>=0 and f.h<=S
    for case in range(2):
        w=[(v+(z-v)*f)/10**7 for v,z in zip(data[j][case],data[j+1][case])]
        assert all(w[i].h==w[i].l==0 for i in range(14) if i not in [0,1,7,8])
        p,q,u,v,T=[w[i] for i in [0,1,7,8,14]]
        for side,(a,b,d,e,J) in enumerate([(p,u,q,v,T),(u,p,v,q,R*(p+u)-T)]):
            arr=[(a,r*a),(b,k*b),(d,-k*d),(e,-r*e),(0,-J)]
            for i in range(5):
                X=Y=0
                for j1 in range(i,5):
                    X+=arr[j1][0];Y+=arr[j1][1]
                    if case*side:
                        if i==0 and j1<4:continue
                    elif i>0 and j1==4:continue
                    assert (X*X+Y*Y)*L*L<(p+q+u+v)*(p+q+u+v),('early',side,case,i,j1)
def verify(k,bridge=False):
    r=1/k;R=r+k;c=1/root(1+k*k);s=k*c
    h=solve(k)
    _,x,w,D,m,n,ca,sa,cb,sb,p,A=fun(k,h)
    assert h>0 and 0<cb<ca<s and x>0 and w>0 and m>0 and n>0 and p>0 and A>0
    assert 2*sa*ca*c+(ca*ca-sa*sa)*s<0 # sin(2a+t)
    g=atan_small((sb*ca-cb*sa)/(ca*cb+sa*sb))
    L=2*(p+c*A+s*g)
    assert 0<L<1
    early(k,L)
    # suffix after t
    if not bridge:assert p+A<2*s*s
    else:assert ca<s and n>0
    X=ca-cb+k*(sb-sa);Y=k*(ca-cb)-(sb-sa)
    assert Y>0 and (ca+X)*(ca+X)+(sa-Y)*(sa-Y)<1 and c+g<1
    assert k*(sb-sa)<cb
    # no down, t late, omit first group
    assert (1-p-A)*(1-p-A)+(p*k+Y+sb-sa)*(p*k+Y+sb-sa)<1
    assert k*(ca-cb)<p*k
    # escape
    points=[(x+w,0),(x,h),(-x,h),(-x-w,0)]
    def check(C,F):
        def H(X,Y):return I(max((conv(X)*a+conv(Y)*b).l for a,b in points))
        assert H(C+k*F,k*C-F)+H(-C+r*F,r*C+F)+H(-R*F,-R*C)>1,("orientation",C,F)
    for C,F in [(-1,0),(c,s),(s,-c),(-s,c)]:check(C,F)
    for side in [1,-1]:
        for kind in range(3 if side<0 else 2):
            scores=[]
            for C,F in [(ca,side*sa),(cb,side*sb)]:
                U,V=[(-C,-F),(s*C+c*F,s*F-c*C),(c*C-s*F,s*C+c*F)][kind]
                scores.append([[(X*i+Y*j).l for i,j in points] for X,Y in [(U+k*V,k*U-V),(-U+r*V,r*U+V),(-R*V,-R*U)]])
            assert any(all(sum(row[i] for row,i in zip(rows,choice))>S for rows in scores)
                       for choice in itertools.product(range(4),repeat=3)),(side,kind,k)
    return L
def run(l,u):
    try:verify(I(l,u));return 1
    except (ValueError,AssertionError):
        if u-l<=S//10**7:raise
        m=(l+u)//2
        return run(l,m)+run(m,u)
if __name__=='__main__':
    assert __debug__ and all(len(row)==15 and min(row[:14])>=0 for block in data for row in block)
    for j in range(497,627):
        print(j,run(j*S//1000,(j+1)*S//1000),flush=True)
