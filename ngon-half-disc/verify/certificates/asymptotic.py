"""Exact formal expansion of q_n 2^m/n to any fixed order. m=n-1."""
import sys
from functools import cache
import sympy as sp
from sympy.utilities.iterables import multiset_partitions

K = int(sys.argv[1]) if len(sys.argv)>1 else 4
m,w,u=sp.symbols('m w u')  # u=1/m, w=pi^2
S = sp.symbols('S1:'+str(K+1)) # S[j-1] means sum X_i^(2j+1)
@cache
def moment(exps):
    """Group factors with identical coordinate index by set partitions."""
    powers=[2*j+1 for j,k in enumerate(exps,1) for _ in range(k)]
    if not powers:
        return sp.Integer(1)
    f=0
    for part in multiset_partitions(list(range(len(powers)))):
        f+=sp.ff(m,len(part))*sp.prod(sp.factorial(sum(powers[i] for i in block)) for block in part)
    return sp.cancel(f/sp.rf(m,sum(powers)))
assert sp.cancel(moment((1,))-6/((m+1)*(m+2)))==0
assert sp.cancel(moment((2,))-(720*m+36*m*(m-1))/sp.rf(m,6))==0
# Coefficients in t, where S_(2j+1) is multiplied by t^j.
s=[0]*(K+1)
def power(k,d):
    if k==0:return int(d==0)
    if d<k:return 0
    return sp.expand(sum(s[i]*power(k-1,d-i) for i in range(1,d-k+2)))
for d in range(1,K+1):
    for j in range(1,d+1):
        k=2*j+1
        coeff=(-1)**(j+1)*w**j/(2*sp.factorial(k))
        s[d]+=coeff*(power(k,d)+S[j-1]*sum(sp.binomial(k,h)*power(h,d-j) for h in range(k+1)))
    s[d]=sp.expand(s[d])
    print('s weight',d,'=',s[d])
p=1
for d in range(1,K+1):
    for h in range(1,d+1):
        # Minimum inverse power of m is 2*d-h
        if 2*d-h>K:continue
        for exps,c in sp.Poly(power(h,d),*S).terms():
            assert sum(j*k for j,k in enumerate(exps,1))==d
            f=sp.cancel(moment(exps)*sp.ff(m,h)/sp.factorial(h))
            p+=c*sp.series(f.subs(m,1/u),u,0,K+1).removeO()
p=sp.expand(p)
for d in range(K+1):
    print('m^(-%d)' % d, '=',sp.factor(p.coeff(u,d)))
assert sp.expand(p.coeff(u,1)-w/2)==0
if K>=2:assert sp.expand(p.coeff(u,2)-w**2/8+3*w/2)==0
if K>=3:assert sp.expand(p.coeff(u,3)-w*(w**2+30*w+168)/48)==0
print('coefficients through m^-%d match the paper' % min(K,3))
