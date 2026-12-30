"""Local certificate for (c). Fixed point interval arithmetic with integer endpoints."""
from math import isqrt
import sympy as sp
scale=2**90
class I:
    def __init__(self,a,b=None):
        if b is None:
            assert type(a)==int
            self.lo=self.hi=a*scale
        else:
            assert type(a)==type(b)==int and a<=b
            self.lo,self.hi=a,b
    def __repr__(self):
        return '[%.8g, %.8g]'%(self.lo/scale,self.hi/scale)
    def __neg__(self): return I(-self.hi,-self.lo)
    def __add__(self,o):
        o=iv(o)
        return I(self.lo+o.lo,self.hi+o.hi)
    __radd__=__add__
    def __sub__(self,o):return self+(-o)
    def __rsub__(self,o):return (-self)+o
    def __mul__(self,o):
        o=iv(o)
        p=[x*y for x in (self.lo,self.hi) for y in (o.lo,o.hi)]
        return I(min(p)//scale,-(-max(p)//scale))
    __rmul__=__mul__
    def inv(self):
        if self.hi<0:return -(-self).inv()
        assert self.lo>0
        return I(scale**2//self.hi,-(-scale**2//self.lo))
    def __truediv__(self,o):return self*iv(o).inv()
    def __rtruediv__(self,o):return self.inv()*o
    def sqrt(self):return I(isqrt(self.lo*scale),isqrt(self.hi*scale)+1)
def iv(x):return x if isinstance(x,I) else I(x)
J=range(5)
class Jet:
    def __init__(self,x,d=None,h=None):
        self.x=x
        self.d=d if d is not None else [0]*5
        self.h=h if h is not None else [[0]*5 for i in J]
    def __neg__(self):return self*(-1)
    def __add__(self,o):
        if not isinstance(o,Jet):return Jet(self.x+o,self.d,self.h)
        return Jet(self.x+o.x,[a+b for a,b in zip(self.d,o.d)],
          [[self.h[i][j]+o.h[i][j] for j in J] for i in J])
    __radd__=__add__
    def __sub__(self,o):return self+(-o)
    def __rsub__(self,o):return (-self)+o
    def __mul__(self,o):
        if not isinstance(o,Jet):
            return Jet(self.x*o,[a*o for a in self.d],[[a*o for a in row] for row in self.h])
        return Jet(self.x*o.x,[a*o.x+b*self.x for a,b in zip(self.d,o.d)],
          [[self.x*o.h[i][j]+o.x*self.h[i][j]+self.d[i]*o.d[j]+self.d[j]*o.d[i] for j in J] for i in J])
    __rmul__=__mul__
    def chain(self,y,yp,ypp):
        return Jet(y,[a*yp for a in self.d],
          [[yp*self.h[i][j]+ypp*self.d[i]*self.d[j] for j in J] for i in J])
    def inv(self):
        v=1/self.x
        return self.chain(v,-v*v,2*v*v*v)
    def __truediv__(self,o):
        if isinstance(o,Jet):return self*o.inv()
        return self*(iv(o).inv() if isinstance(self.x,I) else sp.S.One/o)
    def __rtruediv__(self,o):return self.inv()*o
    def sqrt(self):
        y=sr(self.x)
        return self.chain(y,1/(2*y),-1/(4*y*y*y))
def sr(a):return a.sqrt() if isinstance(a,(Jet,I)) else sp.sqrt(sp.simplify(a))
def side(C,M,E):
    S=1-C
    P=M*M-E*E
    H=C*P-(M-1)*(M-1)
    D=8*M-4-3*S*P
    F=2*M-3*S*P
    p=2*(F+3*(M-E)-2)/D
    q=2*(F+3*(M+E)-2)/D
    r=1+2*F/D
    j=r-4/D
    N=p*q
    W=(1+r-N+sr((p-q)*(p-q)+N*(2+2*r+N)))/2
    w=W+N
    k=1+N/W
    M2=M+((M+E)*p+(M-E)*q)/2
    MQ=M+(M2-M)*r/W
    T=1+(j-1)*r/W
    EQ=E*T
    B=S*M-1
    R=4*C*P/D
    DX=-3*E*(T*B+C*MQ-6*R/(D*W))/2
    QX=M-1-3*(MQ*B+C*E*EQ+R*(1+r)/(2*W))/2
    B2=r*B+4*C*M/D
    ZZ=(M-1)*(3*B-1)+k*(M2-1)*(3*B2-1)
    return [MQ,EQ,QX/sr(H),DX/sr(H),ZZ/(w*sr(H))]
def equations(v):
    C,m,e,n,f=[Jet(a,[int(i==j) for i in J]) for j,a in enumerate(v)]
    A=side(C,m,e)
    B=side(C,n,f)
    return [A[i]-B[i] if i<2 else A[i]+B[i] for i in J]
def scalar(F):return 6*F[4]+13*F[1]+4*F[2]
def reduce_rows(a,cols):
    a=[list(row) for row in a]
    for i,j in enumerate(cols):
        l=max(range(i,len(a)),key=lambda l:abs(a[l][j].lo+a[l][j].hi))
        a[i],a[l]=a[l],a[i]
        a[i]=[u/a[i][j] for u in a[i]]
        for k in range(len(a)):
            if i!=k:
                a[k]=[u-a[k][j]*v for u,v in zip(a[k],a[i])]
    return a
bip=[sp.Rational(1,6),sp.S.One,sp.Rational(1,5),sp.S.One,-sp.Rational(1,5)]
F=equations(bip)
assert all(x.x==0 for x in F)
assert all(a==0 for a in scalar(F).d)
m=(11-sp.sqrt(5))/6
assert all(sp.simplify(a)==0 for a in side(sp.S.One/3,m,2-m)[2:])
print('Both centers and the vanishing gradient checked exactly.')
def check(b,p):
    F=equations(p)
    reduce_rows([x.d for x in F],J)
    print('Pyramid neighborhood: nonsingular interval Jacobian')
    F=equations(b)
    A=reduce_rows([x.d for x in F[:3]],[1,2,3])
    Y=[[I(1),-A[0][0],-A[1][0],-A[2][0],I(0)],
       [I(0),-A[0][4],-A[1][4],-A[2][4],I(1)]]
    H=scalar(F).h
    def form(u,v):return sum(H[i][j]*u[i]*v[j] for i in J for j in J)
    a,c=form(Y[0],Y[0]),form(Y[1],Y[1])
    z=form(Y[0],Y[1])
    print('Bipyramid neighborhood: projected Hessian',a,z,c,'det',a*c-z*z)
    assert a.lo>0 and (a*c-z*z).lo>0
# Dyadic box centers, in units of 2^-30
def box(a,r):
    return [I((x-r)*scale,(x+r)*scale)/2**30 for x in a]
B=[round(x*2**30) for x in bip]
P=[round(x*2**30) for x in [sp.S.One/3,m,2-m,m,2-m]]
B=list(map(int,B));P=list(map(int,P))
for centers,exact in [(B,bip),(P,[sp.S.One/3,m,2-m,m,2-m])]:
    for x,y in zip(centers,exact):
        assert abs(x-y*2**30)<1
print(B,P)
check(box(B,4096),box(P,4096))
