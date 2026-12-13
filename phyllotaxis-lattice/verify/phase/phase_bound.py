"""Pure integer interval check of the two limiting four-cut examples."""
from math import isqrt, factorial, comb
S=10**30
def ceilq(a,b):return -((-a)//b)
class I:
    def __init__(self,l,r=None):
        self.l,self.r=(l*S,l*S) if r is None else (l,r)
        assert self.l<=self.r
    def __add__(x,y):
        y=box(y);return I(x.l+y.l,x.r+y.r)
    __radd__=__add__
    def __neg__(x):return I(-x.r,-x.l)
    def __sub__(x,y):return x+-box(y)
    def __rsub__(x,y):return -x+y
    def __mul__(x,y):
        y=box(y);a=[v*w for v in (x.l,x.r) for w in (y.l,y.r)]
        return I(min(a)//S,ceilq(max(a),S))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=box(y);assert y.l>0
        return x*I(S*S//y.r,ceilq(S*S,y.l))
    def __pow__(x,n):
        z=I(1)
        for i in range(n):z=z*x
        return z
    def __repr__(x):return '[%d,%d]e-12'%(x.l//(S//10**12),ceilq(x.r,S//10**12))
def box(x):return x if isinstance(x,I) else I(x)
def root(x):
    x=box(x);return I(isqrt(x.l*S),isqrt(x.r*S)+1)
def trig(x,i):
    assert 0<=x.l<=x.r<=2*S
    return sum((-1)**j*x**(2*j+i)/factorial(2*j+i) for j in range(20))+I(-1,1)*(2**40*S//factorial(40)+1)
def pin(k):return I(k*10**10,(k+1)*10**10)
pi=pin(314159265358979323846)
# Machin identity, alternating series at positive arguments
def at(n):return sum(I((-1)**j)/((2*j+1)*n**(2*j+1)) for j in range(20))+I(-1,1)*(S//n**41+1)
v=16*at(5)-4*at(239)
assert pi.l<=v.l<=v.r<=pi.r
q=I(9)/20; sq=trig(q,1);cq=trig(q,0)
lo,hi=0,15*10**19
while hi-lo>1:
    mid=(lo+hi)//2;sn=trig(I(mid*10**10,mid*10**10),1)
    if sn.r<2*sq.l:lo=mid
    elif sn.l>2*sq.r:hi=mid
    else:raise ValueError
p=pin(lo)
assert trig(I(p.l,p.l),1).r<2*sq.l and trig(I(p.r,p.r),1).l>2*sq.r
def integral(m,n):
    a=pi/3;b=q+p if m==1 else 2*pi/3
    sa=root(3)/2;ca=I(1)/2
    sb=trig(b,1) if m==1 else sa
    cb=trig(b,0) if m==1 else -ca
    assert b.l>a.r and b.r-a.l<2*S and cb.l>=-S//2 and cb.r<=S//2
    v=m*m+n*n
    r=-I(2*m*n)/v
    f=[b-a,sb-sa]
    for j in range(2,61):
        f.append((sb*cb**(j-1)-sa*ca**(j-1)+(j-1)*f[-2])/j)
    # Keep powers of r/4 and binomial in the same recurrence to avoid large absolute errors.
    c=I(1);s=I(0)
    for j in range(61):
        s+=f[j]*c
        c=c*r*(2*j+1)/(2*j+2)
    return (s+I(-1,1)*(2*S//2**60+1))*m*n/root(v)
for inv in (5000,10000):
    L=2*cq+trig(p,0); d=[I(0)];u=[I(0),cq]
    for j in (1,2,3,4):
        m,n=len(d),len(u)
        T=root(m*m+n*n+m*n)
        J=integral(m,n)
        offset=(I(1)/2 if j==1 else (sum(u)/n-sum(d)/m)/L)-inv*J/(m*n)
        d=[v+(T-L)*i/m for i,v in enumerate(d)]
        u=[v+(T-L)*i/n for i,v in enumerate(u)]
        shift=sum(d)/m-sum(u)/n+T*offset
        def mod(x):
            z=x-T*(x.l//T.l)
            assert z.l>=0 and z.r<T.l
            return z
        word=sorted([(mod(v),False) for v in d]+[(mod(v+shift),True) for v in u],key=lambda pair:pair[0].l)
        height=0;levels=[]
        for i,(x,up) in enumerate(word):
            assert (x-word[i-1][0]+(T if i==0 else 0)).l>S//20
            if up:levels.append(height)
            height+=m if up else -n
        print(inv,j,J,''.join('U' if up else 'D' for x,up in word),max(levels)-min(levels))
        d=[-x for x,up in reversed(word) if up];u=[-x for x,up in reversed(word)];L=T
