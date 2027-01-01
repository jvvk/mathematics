"""Round 6. Reduced stationary branches. All arguments are radians.
Real arithmetic uses floats (discovery), Arb (certificate) or jets of Arb.
A list of multiplicities includes the two end gaps. Indices start at zero.
"""
from typing import NamedTuple
from itertools import product,combinations
import math
from flint import arb
class No(Exception):pass
class Wide(Exception):pass
def num(x):
    return x.x if isinstance(x,Jet) else x
def check(flag):
    if not flag: raise No
def ge(x,y=0):
    if num(x)<num(y):raise No
def between(x,l,h):
    ge(x,l);ge(h,x)
def zero(x):
    ge(x);ge(-x)
def positive(x):
    if not num(x)>0:raise Wide

class Jet:
    __slots__='x','v'
    def __init__(self,x,v):
        self.x=x;self.v=v
    def __neg__(self):
        return Jet(-self.x,[-a for a in self.v])
    def __add__(self,y):
        if isinstance(y,Jet):return Jet(self.x+y.x,[a+b for a,b in zip(self.v,y.v)])
        return Jet(self.x+y,self.v)
    __radd__=__add__
    def __sub__(self,y):
        return self+-y
    def __rsub__(self,y):
        return -self+y
    def __mul__(self,y):
        if isinstance(y,Jet):return Jet(self.x*y.x,[a*y.x+self.x*b for a,b in zip(self.v,y.v)])
        return Jet(self.x*y,[a*y for a in self.v])
    __rmul__=__mul__
    def __truediv__(self,y):
        if isinstance(y,Jet):
            q=self.x/y.x
            return Jet(q,[(a-q*b)/y.x for a,b in zip(self.v,y.v)])
        return Jet(self.x/y,[a/y for a in self.v])
    def __rtruediv__(self,y):
        return Jet(y/self.x,[-a*y/(self.x**2) for a in self.v])
    def __pow__(self,n):
        return Jet(self.x**n,[a*(n*self.x**(n-1)) for a in self.v])
    def chain(self,y,d):
        return Jet(y,[a*d for a in self.v])
    def sqrt(self):
        y=self.x.sqrt()
        return self.chain(y,1/(2*y))
    def sin(self):return self.chain(self.x.sin(),self.x.cos())
    def cos(self):return self.chain(self.x.cos(),-self.x.sin())
    def tan(self):
        y=self.x.tan()
        return self.chain(y,1+y*y)
    def atan(self):return self.chain(self.x.atan(),1/(1+self.x*self.x))
def sin(x):return x.sin() if hasattr(x,'sin') else math.sin(x)
def cos(x):return x.cos() if hasattr(x,'cos') else math.cos(x)
def tan(x):return x.tan() if hasattr(x,'tan') else math.tan(x)
def atan(x):return x.atan() if hasattr(x,'atan') else math.atan(x)
def sqrt(x):return x.sqrt() if hasattr(x,'sqrt') else math.sqrt(x)
def sq(x):return x*x
class Param:
    def __init__(self,a):
        self.a=a;self.aa=a*a
        self.b=((arb.pi() if isinstance(num(a),arb) else math.pi)-a)/2
        self.S=cos(a/2);self.C=sin(a/2);self.h=self.C/self.S
    def k(self,x):return 2*sq(sin(x*self.a/2)/self.a)
    def j(self,x):return sin(x*self.a)/self.a
    def T(self,x):return tan(x*self.a/2)/self.a
    def e(self,x):
        if isinstance(num(x),arb) or isinstance(num(self.a),arb):
            return (x*self.a-sin(x*self.a))/(self.aa*self.a)
        return sum((-1)**(i+1)*self.aa**(i-1)*x**(2*i+1)/math.factorial(2*i+1) for i in range(1,8))
    def H(self,u,v,g):
        return (self.k(g)-self.k(u)-self.k(v))/(1+cos(g*self.a))

class Geometry:
    def __init__(self,p,m,z):
        self.m=m;self.z=z;self.p=p
        D=2*sqrt(m*m+sq(z*p.h));self.D=D
        s=sqrt(D*D-1);self.s=s
        r=atan(s);self.r=r
        beta=-atan(z*p.h/m);self.beta=beta
        self.t=[(m+z-p.C)/p.S,(m-z-p.C)/p.S]
        self.y=[p.b-2*atan(t) for t in self.t]
        self.span=[(self.y[0]-r-beta)/p.a,(self.y[1]-r+beta)/p.a]
        self.U=2*(s-r)+sum(self.t)+sum(self.y)
        self.dm=4*m/(D*D);self.dz=4*z/(D*D)
        self.J=[(2/p.S)/(1+t*t) for t in self.t]
    def eq(self,A,B,w):
        p=self.p;s=self.s
        j,k=self.J
        M=self.dm;Z=self.dz
        # each derivative divided by a^2
        u=(2*s*M+2/p.S-j-k)/p.aa
        v=(2*s*Z*p.h**2- (8/p.S**2)*((self.m-p.C)/p.S)*(-self.z)/((1+self.t[0]**2)*(1+self.t[1]**2)))/p.aa
        r=(w[0]+w[1]-(A[0]+A[1])*self.D**2)/s
        b=(w[0]-w[1])*p.h
        g=w[0]*j-B[0]/p.S;h=w[1]*k-B[1]/p.S
        return (u+r*M+b*Z+g+h, v+r*Z*p.h**2-b*M+g-h)

class Branch(NamedTuple):
    reps:tuple
    short:int # -1 unless there is a short gap
    mode:str  # compressed bridges
    free:tuple # independent free M bridges
    dep:int # dependent bridge, else -1
    def count(self):return sum(self.reps)
    def fixed(self):return self.short<0 and self.dep<0
    def dim(self):return len(self.free)+int(self.fixed())
    def label(self):
        st=''.join(('s' if self.short==i else str(m))+(self.mode[i] if i<len(self.mode) else '') for i,m in enumerate(self.reps))
        return st+'_'+''.join(map(str,self.free))+('/'+str(self.dep) if self.dep>=0 else '')

def positions(lo,hi):
    """Possible feature positions, including the two ends when allowed."""
    mid=(lo+hi)//2
    return sorted({j for j in (lo,lo+1,hi-1,hi,mid-1,mid,mid+1)
                   if lo<=j<=hi and (min(j-lo,hi-j)<=1 or abs(2*j-lo-hi)<=2)})

def branches(n,short=-1,balanced=True):
    # Original free positions. Compressed labels follow below.
    ends=sorted(set([0,n-2]))
    eligible=[e for e in ends if short not in (e,e+1)]
    if short>=0:
        choices=[(subset,-1,'') for k in range(len(eligible)+1) for subset in combinations(eligible,k)]
    else:
        choices=[((),-1,'')]
        for i in (positions(0,n-2) if balanced else range(n-1)):
            if i in ends:choices.append(((),i,'M'))
            choices.append(((),i,'K'))
            others=[j for j in ends if j!=i]
            for k in range(len(others)+1):
                for subset in combinations(others,k):choices.append((subset,i,'A'))
        if n>=3:choices.append(((0,),n-2,'M'))
    for free,dep,letter in choices:
        big=set(free)
        if dep>=0:big.add(dep)
        if short>=0 and not free and short not in (1,n-2,(n-1)//2) and n>=5:continue
        exceptional={0,n-1}
        if short>=0:exceptional.add(short)
        for i in big:exceptional.update((i,i+1))
        bd=sorted({j for i in exceptional for j in (i-1,i) if 0<=j<n-1})
        reps=tuple(b-a for a,b in zip([-1]+bd,bd+[n-1]))
        short2=-1 if short<0 else len([i for i in bd if i<short])
        def mark(i):
            if i==dep:return letter
            if i in free:return 'M'
            if short in (i,i+1):return 'AMK'
            if i in ends:return 'M'
            return 'MK'
        for seq in product(*(mark(i) for i in bd)):
            yield Branch(reps,short2,''.join(seq),tuple(bd.index(i) for i in free),bd.index(dep) if dep>=0 else -1)

class Answer(NamedTuple):
    d:list
    u:list
    gaps:list
    lengths:list
    flows:list
    price:object
    start:object
    end:object
    eq:list

def solve(p,s,t,span,b,var,verify=True):
    reps,h,mark,free,dep=b
    n=len(reps)
    g=[1]*(n-1);l=[1]*n
    E=span-(2*b.count()-1)
    eq=[]
    for i,v in zip(free,var):
        g[i]=v;E=E-(v-1)
    if dep>=0:g[dep]=1+E
    elif h>=0:l[h]=1+E
    else:eq.append(E)
    if verify:
        if h>=0:between(l[h],0,1)
        for i,w in enumerate(g):
            ge(w,1)
            if mark[i]!='A':ge(2,w)
    # L,R coefficients for each split marginal = first*k + second*j
    L=[(1,s/p.a)];R=[]
    for i,c in enumerate(mark):
        coeff=(1,p.T(g[i])) if c=='M' else (2,0)
        R.append(coeff);L.append(coeff)
    R.append((1,t/p.a))
    d=[];u=[]
    left=0
    while left<n:
        right=left
        while right<n-1 and mark[right]=='K':right+=1
        if left==right and L[left][0]==R[left][0]==2:
            d.append(l[left]/2)
            u.append(l[left]/2)
            left+=1
            continue
        # K equalities give left cuts d_0+offset. Force balance solves d_0.
        f=B=C=off=0
        offsets=[]
        for i in range(left,right+1):
            offsets.append(off)
            if verify:ge(l[i],off)
            x=off;y=l[i]-off
            for sign,(k,j),z in [(1,L[i],x),(-1,R[i],y)]:
                k=k+2*(reps[i]-1)
                K=p.k(z);J=p.j(z);cs=cos(p.a*z)
                f=f+sign*(k*K+j*J)
                B=B+k*J+j*cs
                C=C+sign*(k*cs-p.aa*j*J)
            if i<right:off=off+g[i]-l[i]
        rad=B*B-2*C*f-p.aa*f*f
        if verify:
            ge(-f);ge(rad);ge(B)
            positive(rad);positive(B)
        root=2*atan(-p.a*f/(B+sqrt(rad)))/p.a
        for i,o in enumerate(offsets,left):
            x=root+o;y=l[i]-x
            if verify:
                between(x,0,1);between(y,0,1)
                if i not in (0,n-1):
                    ge(arb('.604'),x);ge(arb('.604'),y)
                    if i!=h:ge(x,arb('.396'));ge(y,arb('.396'))
                elif i!=h:ge(arb('.32'),x if i==0 else y)
            d.append(x);u.append(y)
        left=right+1
    flows=[]
    for i,c in enumerate(mark):
        if verify:
            if c=='M':ge(u[i]+d[i+1],g[i])
            if c=='A':ge(g[i],u[i]+d[i+1])
        flows.append(p.H(u[i],d[i+1],g[i]) if c=='M' else 0)
    # first and last gap marginal for each run, interior flow bounds
    price_min=[];price_max=[]
    common=[]
    for i,m in enumerate(reps):
        def marg(z,c):return c[0]*p.k(z)+c[1]*p.j(z)
        x=marg(d[i],L[i])
        if i and mark[i-1]=='K':x=x+flows[i-1]
        if m>1:
            a=2*p.k(d[i]);c=2*p.k(u[i])
            mu=x-c;last=mu+(m-2)*(a-c)
            if verify:
                top=p.H(u[i],d[i],1)
                between(mu,0,top);between(last,0,top)
            price_min.extend([-mu,-last])
            price_max.extend([x,a+last])
            x=a+last
        common.append(x)
        if i<n-1 and mark[i]=='K':
            flows[i]=x-2*p.k(u[i])
            if verify:between(flows[i],0,p.H(u[i],d[i+1],g[i]))
        price_max.append(x)
    w=common[h] if h>=0 else -flows[dep] if dep>=0 else var[0]
    for i in free:eq.append(w+flows[i])
    if verify:
        for z in price_min:ge(w,z)
        for z in price_max:ge(z,w)
        for f in flows:ge(w,-f)
        if h>=0:ge(w)
        if b.count()>=4 and h<0 and dep>=0:ge(w,arb('-.0965'))
    return Answer(d,u,g,l,flows,w,p.k(d[0]),p.k(u[-1]),eq)

def charge(p,s,t,b,ans):
    d,u,g,l=ans[:4]
    P=p.e(d[0])+s/p.a*p.k(d[0])+p.e(u[-1])+t/p.a*p.k(u[-1])
    for i,m in enumerate(b.reps):
        if m>1:P=P+2*(m-1)*(p.e(d[i])+p.e(u[i]))
    for i,(w,r) in enumerate(zip(g,b.mode)):
        x=u[i];y=d[i+1]
        if r=='M':
            if isinstance(num(p.a),arb):z=(2*p.T(w)-w)/p.aa
            else:
                t=w*p.a/2
                z=w**3/4*(1/3+t**2*(2/15+t**2*(17/315+t**2*(62/2835+t**2*(1382/155925)))))
            P=P+p.e(x)+p.e(y)+p.T(w)*(p.k(x)+p.k(y))-z
        else:P=P+2*(p.e(x)+p.e(y))
    return P

def system(p,bs,xx,verify=False):
    m,z=xx[:2];ctr=Geometry(p,m,z)
    dirs=[];extra=[];idx=2
    for i,b in enumerate(bs):
        a=solve(p,ctr.s,ctr.t[i],ctr.span[i],b,xx[idx:idx+b.dim()],verify)
        dirs.append(a)
        extra.extend(a.eq)
        idx+=b.dim()
    eq=ctr.eq([a.start for a in dirs],[a.end for a in dirs],[a.price for a in dirs])
    return list(eq)+extra,ctr,dirs
def value(p,ctr,bs,dirs):
    return ctr.U-p.a**3*sum(charge(p,ctr.s,t,b,a) for t,b,a in zip(ctr.t,bs,dirs))
