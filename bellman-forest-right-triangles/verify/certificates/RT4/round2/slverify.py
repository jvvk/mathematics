from capverify import I,conv,S,verify,atan_small,root
from itertools import product
class Jet:
    def __init__(self,x,d=0):self.x=conv(x);self.d=conv(d)
    def __add__(self,b):
        b=jet(b);return Jet(self.x+b.x,self.d+b.d)
    __radd__=__add__
    def __neg__(self):return Jet(-self.x,-self.d)
    def __sub__(self,b):return self+-b
    def __rsub__(self,b):return b+-self
    def __mul__(self,b):
        b=jet(b);return Jet(self.x*b.x,self.d*b.x+self.x*b.d)
    __rmul__=__mul__
    def __truediv__(self,b):
        b=jet(b);v=self.x/b.x;return Jet(v,(self.d-v*b.d)/b.x)
    def __rtruediv__(self,b):return jet(b)/self
def jet(b):return b if isinstance(b,Jet) else Jet(b)
def sqrt(b):
    v=root(b.x)
    return Jet(v,b.d/(2*v))
def form(k):
    c=1/sqrt(1+k*k);s=k*c;r=1/k
    C=c*c-s*s;S2=2*s*c
    # sin b + k cos b = sin 2t + k/2
    v=c*(S2+k/2);u=sqrt(1-v*v)
    sb=v*c+u*s;cb=v*s-u*c
    # cos a - k sin a = cos b - k sin b +1/2 -2s^2
    q=c*(cb-k*sb+Jet(1)/2-2*s*s);z=sqrt(1-q*q)
    ca=q*c+z*s;sa=z*c-q*s
    # P*h - Q*d = e, U*h - V*d = f
    P=r*sa+ca;Q=C*(sa+k*ca);e=sa+s*ca-s
    U=(r-k)*sb+2*cb;V=(C-k*S2)*sb+(k*C+S2)*cb;f=c*sb+s*cb-s
    den=Q*U-P*V
    h=(Q*f-V*e)/den;d=(P*f-U*e)/den
    return d,h,ca,sa,cb,sb
def early(k,L):
    r=1/k;R=k+r
    for case,row in enumerate([(291,163,291,163,745),(314,0,292,269,720)]):
        p,q,u,v,T=[conv(a)/1000 for a in row]
        for side,(a,b,d,e,J) in enumerate([(p,u,q,v,T),(u,p,v,q,R*(p+u)-T)]):
            arr=[(a,r*a),(b,k*b),(d,-k*d),(e,-r*e),(0,-J)]
            for i in range(5):
                X=Y=0
                for j in range(i,5):
                    X+=arr[j][0];Y+=arr[j][1]
                    if case*side:
                        if i==0 and j<4:continue
                    elif i>0 and j==4:continue
                    assert (X*X+Y*Y)*L*L<(p+q+u+v)*(p+q+u+v),('early',side,case,i,j,k)
def checksl(k):
    r=1/k;R=k+r;c=1/root(1+k*k);s=k*c
    arr=form(Jet(k,1));d,h,ca,sa,cb,sb=[v.x for v in arr]
    assert arr[0].d<0
    C=c*c-s*s;F=2*c*s
    x=(1-R*h-d*(C-k*F))/2;w=c-r*h-2*x
    X=x+d*C;H=h-d*F;D=X+x+w
    m=-(2*X+k*H)*ca+k*D*sa
    n=(D+k*H)*cb-(k*D-H)*sb
    p=conv(1)/2-ca;A=cb-k*(sb-sa)
    assert H>0 and h>0 and 0<cb<ca<s and x>0 and w>0 and m>0 and n>0 and p>0 and A>0
    assert 2*sa*ca*c+(ca*ca-sa*sa)*s<0
    g=atan_small((sb*ca-cb*sa)/(ca*cb+sa*sb))
    L=2*(p+c*A+s*g)
    assert 0<L<1
    early(k,L)
    xx=ca-cb+k*(sb-sa);Y=k*(ca-cb)-(sb-sa)
    assert Y>0 and (ca+xx)*(ca+xx)+(sa-Y)*(sa-Y)<1 and c+g/2<1
    assert (1-p-A)*(1-p-A)+(p*k+Y+sb-sa)*(p*k+Y+sb-sa)<1
    assert k*(ca-cb)<p*k
    pts=[(x+w,0),(x,h),(-x,h),(-x-w,0),(X,H),(-X,H)]
    def check(U,V):
        def score(Z,Y):return max((conv(Z)*i+conv(Y)*j).l for i,j in pts)
        assert score(U+k*V,k*U-V)+score(-U+r*V,r*U+V)+score(-R*V,-R*U)>S
    for U,V in [(-1,0),(c,s),(s,-c),(-s,c)]:check(U,V)
    for side in [1,-1]:
        check(-C,-side*F)
        check(c*C-s*side*F,s*C+c*side*F)
        check(s*C+c*side*F,s*side*F-c*C)
        for kind in range(3 if side<0 else 2):
            scores=[]
            for G,J in [(ca,side*sa),(cb,side*sb)]:
                U,V=[(-G,-J),(s*G+c*J,s*J-c*G),(c*G-s*J,s*G+c*J)][kind]
                scores.append([[(X1*i+Y1*j).l for i,j in pts] for X1,Y1 in [(U+k*V,k*U-V),(-U+r*V,r*U+V),(-R*V,-R*U)]])
            assert any(all(sum(row[i] for row,i in zip(rows,choice))>S for rows in scores)
                       for choice in product(range(6),repeat=3)),(side,kind,k)
    return L
def run(l,u):
    try:
        checksl(I(l,u))
        if l>=496*S//1000:verify(I(l,u),True)
        return 1
    except (ValueError,AssertionError):
        if u-l<S//10**7:raise
        m=(l+u)//2
        return run(l,m)+run(m,u)
if __name__=='__main__':
    assert __debug__
    for j in range(469,497):
        print(j,run(j*S//1000,(j+1)*S//1000),flush=True)
    for i in (49649901103,49649901105):
        d=form(Jet(conv(i)/10**11))[0].x
        assert d>0 if i%10==3 else d<0
    print("PASS slant transition")
