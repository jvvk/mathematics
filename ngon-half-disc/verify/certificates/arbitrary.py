"""Any n, any accuracy. Rigorous reference implementation, exponential cost.
Use python3 -B arbitrary.py n depth, raising depth as needed.
All decisions use exact rationals or enclosing Arb balls.
"""
import sys
from flint import arb, ctx, fmpq as Q
from functools import lru_cache

def positive(a):
    a=sorted(a)
    k=sum(x<=0 for x in a)
    d=[Q(int(x>0)) for x in a]
    for i in range(k-1,-1,-1):
        left=Q(0)
        for j in range(k,len(a)):
            left=(a[j]*d[j]-a[i]*left)/(a[j]-a[i])
            d[j]=left
    return d[-1]

def _bounds(n,depth,extra):
    assert n>=1 and depth>=0
    if n<4:return Q(0),Q(0)
    scale=2**(depth+20)
    ctx.prec=depth+extra+2*n.bit_length()
    sys.setrecursionlimit(max(sys.getrecursionlimit(),3*depth+200))
    def integer(x):
        b=x*scale
        j=b.mid().floor().unique_fmpz()
        if j is None or not (j-1 < b and b < j+2):
            raise ArithmeticError('increase precision')
        return j
    def f(t):
        return arb(t).sin_pi() if t<1 else arb.pi()*(1-t)
    def deriv(t):
        return arb.pi()*arb(t).cos_pi() if t<1 else -arb.pi()
    def area(x):
        return sum(map(f,x))-arb.pi()
    @lru_cache(maxsize=32768)
    def low(x):
        return integer(area(x))-1
    def visit(v,d):
        l=list(map(low,v))
        if min(l)>0:return scale,scale
        if d==0 or max(l)<0:
            c=[sum(row)/n for row in zip(*v)]
            g=list(map(deriv,c))
            fc=area(c)
            h=[integer(fc+sum(a*(t-b) for a,t,b in zip(g,x,c)))+2 for x in v]
            if max(h)<=0:return 0,0
            if d==0:
                return int((scale*positive(l)).floor()),int((scale*positive(h)).ceil())
        _,i,j=max((sum((a-b)**2 for a,b in zip(v[i],v[j])),i,j)
                  for i in range(n) for j in range(i))
        mid=tuple((a+b)/2 for a,b in zip(v[i],v[j]))
        a,b=visit(v[:i]+[mid]+v[i+1:],d-1)
        e,f=visit(v[:j]+[mid]+v[j+1:],d-1)
        return (a+e)//2,(b+f+1)//2
    v=[tuple(Q(2,j) if i<j else Q(0) for i in range(n)) for j in range(1,n+1)]
    a,b=visit(v,depth)
    return Q(a,scale),Q(b,scale)

def bounds(n,depth):
    extra=80
    while True:
        try:
            return _bounds(n,depth,extra)
        except ArithmeticError:
            extra*=2

def target(n,eps):
    assert eps>0
    depth=0
    while True:
        a,b=bounds(n,depth)
        if b-a<=eps:return a,b
        depth+=2

if __name__=='__main__':
    n,d=map(int,sys.argv[1:])
    a,b=bounds(n,d)
    print(n,d,a,b)
    print('decimal enclosures for the two endpoints:',arb(a),arb(b))
