"""Fixed-point upper bounds and gamma constants."""
from fractions import Fraction as F
from math import factorial as fac, isqrt, prod

D = 10**22
def root_up(x,k):
    # Upper bound for x^(1/k) to within 1/D.
    target = x.numerator * D**k // x.denominator
    if k in (2,4,8):
        y = target
        while k>1:
            y = isqrt(y)
            k //= 2
    else:
        y = 0
        for i in reversed(range(target.bit_length()//k+1)):
            if (y+2**i)**k <= target:
                y += 2**i
    return F(y+1,D)

def gamma2(j,pi):
    # Gamma(j/2) squared
    return (pi if j%2 else 1)*prod(F(i,2)**2 for i in range(j-2,0,-2))

