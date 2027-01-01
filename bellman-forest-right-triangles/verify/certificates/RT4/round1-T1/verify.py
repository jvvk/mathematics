"""Exact verification of all six cases, plus the path. Run with Python 3."""
from fractions import Fraction as Q

# Ordered field Q(sqrt(2),sqrt(3)). A pair at level j denotes a+b*sqrt(j).
def sign(a):
    return a.sign() if isinstance(a,Pair) else int(a>0)-int(a<0)

class Pair:
    def __init__(self,a,b,j):
        self.a,self.b,self.j=a,b,j
    def __neg__(self): return Pair(-self.a,-self.b,self.j)
    def __add__(self,x):
        if not isinstance(x,Pair) or x.j<self.j: return Pair(self.a+x,self.b,self.j)
        if x.j>self.j: return x+self
        return Pair(self.a+x.a,self.b+x.b,self.j)
    __radd__=__add__
    def __sub__(self,x): return self+(-x)
    def __rsub__(self,x): return -self+x
    def __mul__(self,x):
        if not isinstance(x,Pair) or x.j<self.j: return Pair(self.a*x,self.b*x,self.j)
        if x.j>self.j: return x*self
        return Pair(self.a*x.a+self.j*self.b*x.b,self.a*x.b+self.b*x.a,self.j)
    __rmul__=__mul__
    def sign(self):
        a,b,j=self.a,self.b,self.j
        if sign(a)*sign(b)>=0: return sign(sign(a)+sign(b))
        return sign(a)*sign(a*a-j*b*b)
    def __abs__(self): return self*sign(self)
    def __repr__(self): return f'({self.a}+{self.b}r{self.j})'

s=Pair(0,1,2)
r=Pair(0,1,3)
c=(r+1)*s*Q(1,4)
t=(r-1)*s*Q(1,4)
u=[(1,0)]
for _ in range(24):
    x,y=u[-1]
    u.append((c*x-t*y,t*x+c*y))
assert sign(u[24][0]-1)==sign(u[24][1])==0
def dot(v,w):return v[0]*w[0]+v[1]*w[1]
# Upper bound. For a parallelogram, apply the support test to its two generators.
d=2-r
for i in (3,5,6,8,9,12):
    val=0
    for v in [(d,-d),(1+d,0)]:
        contrib=[abs(dot(v,u[(i+k)%24]))*p for k,p in ((-6,1),(0,r),(10,2))]
        val+=sum(contrib)*Q(1,2)
    assert sign(val-r)>=0
    print('upper',15*i,val)

# Lower bound. Each row gives the weights at 0,1,2,12,13,14,18 and the
# portion of the coefficient of h_12 assigned to the positive half.
rows=[
 (2,0,5,0,3,2,0,6),
 (2,2,6,6,6,0,0,7),
 (1,0,1+r*Q(1,2),1,0,1-r*Q(1,2),0,2),
 (0,0,17,0,6,5,0,21),
 (0,0,3,2,3,0,0,5),
 (0,0,12,7,0,0,1,18)]
count=0
for row,weights in enumerate(rows):
    w=[0]*24
    for k,p in zip((0,1,2,12,13,14,18),weights):
        assert sign(p)>=0
        w[k]=p
    W=sum(w)
    bound=W*W*c*c
    load=[w[(j+6)%24]+r*w[j]+2*w[(j-10)%24] for j in range(24)]
    assert all(sign(sum(load[j]*u[j][k] for j in range(24)))==0 for k in (0,1))
    print('case',row+1,'bound',bound)
    for side,(lo,hi) in zip((1,-1),[((1,2),(3,12))[row//3],((1,1),(2,2),(3,12))[row%3]]):
        peak=0
        for a in range(1,13):
            x=y=0
            for b in range(a,13):
                j=(side*b)%24
                q=load[j]
                if b==12:q=weights[-1] if side==1 else q-weights[-1]
                x+=q*u[j][0]
                y+=q*u[j][1]
                if (b<12 and a<lo) or (b==12 and a>hi):continue
                count+=1
                norm=x*x+y*y
                assert sign(bound-norm)>=0
                if sign(norm-peak)>0:
                    peak=norm
                    interval=(a,b)
        print(' ',side,interval,peak)
print('PASS',count,'intervals')
