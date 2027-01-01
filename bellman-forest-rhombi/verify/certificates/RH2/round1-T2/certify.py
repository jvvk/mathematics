"""Exact rational enclosures for the 45-degree constants. Standard library only."""
from fractions import Fraction as F
from math import isqrt

scale = 10**40

class I:
    def __init__(self, lo, hi=None):
        self.lo, self.hi = F(lo), F(hi if hi is not None else lo)
        assert self.lo <= self.hi

    def __add__(self, other):
        other = interval(other)
        return I(self.lo+other.lo, self.hi+other.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = interval(other)
        v = [x*y for x in (self.lo,self.hi) for y in (other.lo,other.hi)]
        return I(min(v), max(v))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = interval(other)
        assert other.lo > 0
        return self * I(1/other.hi, 1/other.lo)

    def __rtruediv__(self, other):
        return interval(other) / self

def interval(x):
    return x if isinstance(x,I) else I(x)

def sqrt(x):
    def down(y):
        return isqrt(y.numerator*scale**2//y.denominator)
    x = interval(x)
    return I(F(down(x.lo),scale), F(down(x.hi)+1,scale))

def atan(x):
    # For 0 < x < 1, 20 terms bound below and 21 terms above.
    assert 0 < x.lo <= x.hi < 1
    def series(t,n):
        return sum((-1)**i*t**(2*i+1)/(2*i+1) for i in range(n))
    return I(series(x.lo,20), series(x.hi,21))

def check(name,x,lo,hi):
    assert F(lo) < x.lo <= x.hi < F(hi)
    print(lo, '<', name, '<', hi)

R = sqrt(2)
C = sqrt(2-R)/2
S = sqrt(2+R)/2
def difference(s):
    z = 2*s*S
    return C + S*sqrt((1-z)/(1+z)) - 1/(2*sqrt(1-s*s))

s = I('0.49589152255366476831850708','0.49589152255366476831850709')
check('X-d at lower endpoint', difference(s.lo), '1e-26','3e-26')
check('X-d at upper endpoint', difference(s.hi), '-1e-26','-1e-27')
check('X-d at 1/2',difference(F(1,2)), '-0.011','-0.010')
z = 2*s*S
w = sqrt(1-z*z)
ca,sa = C*z+S*w, S*z-C*w
cc = sqrt(1-s*s)
check('cos(c)',cc,'0.868','0.869')
check('cos(pi/4+c)',(cc-s)/R,'0.263','0.265')
# The positive sine and cosine of a-c place it in (0, pi/2).
gap = atan((sa*cc-ca*s)/(ca*cc+sa*s))
L = 2*(gap+ca/S)
check('a-c',gap,'0.24715188442361626','0.24715188442361627')
check('normalized length',L,'2.05442146858278334','2.05442146858278335')
check('escape length',L/R,'1.45269535185011180','1.45269535185011181')
