"""Exact independent checks of the biased contour recurrence and of its scalar reduction.
Run python3 check.py. Uses fractions for the combinatorics, SymPy only for the final identities.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict, Counter
from functools import lru_cache
from math import prod

def require(x):
    if not x:
        raise AssertionError

@lru_cache(None)
def paths(n):
    if n==0: return [(0,)]
    if n==1: return []
    return [(0,)+tuple(1+t for t in e)+f for k in range(0,n-1,2)
            for e in paths(k) for f in paths(n-2-k)]
def strict(n):
    return [(0,)+tuple(1+t for t in e)+(0,) for e in paths(n-2)]
def c(p,i): return p if i%2==0 else 1-p
def wt(x,p): return prod(c(p,min(i,j)) for i,j in zip(x,x[1:]))

def trace(x,y):
    """Graph on grid vertices. Faces indexed by x and y. A stitch separates scores h and h+1."""
    h=max(x)
    require(h==max(y))
    E=defaultdict(list)
    def connect(a,b):
        E[a].append(b)
        E[b].append(a)
    for i in range(1,len(x)-1):
        for j in range(1,len(y)):
            if x[i]+min(y[j-1],y[j])==h:
                connect((i,j),(i+1,j))
    for j in range(1,len(y)-1):
        for i in range(1,len(x)):
            if y[j]+min(x[i-1],x[i])==h:
                connect((i,j),(i,j+1))
    require(all(len(e)==2 for e in E.values()))
    # Vertex on the first of the two bridges at the first maximum of x.
    a=(x.index(h),1)
    seen=set()
    todo=[a]
    while todo:
        v=todo.pop()
        if v in seen: continue
        seen.add(v)
        todo.extend(E[v])
    require({min(i for i,j in seen),max(i for i,j in seen)}=={1,len(x)-1})
    require({min(j for i,j in seen),max(j for i,j in seen)}=={1,len(y)-1})
    return len(seen),len(E)

def V(x): return Counter(x[1:-1])
def U(x): return Counter(min(i,j) for i,j in zip(x,x[1:]))

def check_coeffs(N,p,q):
    # Compare coefficient by coefficient in two independent duration variables.
    # Multiply through by the unconditioned masses of the two parent excursions.
    phases=list(product((p,1-p),(q,1-q)))
    D=defaultdict(list)
    for n in range(2,N+1,2):
        for x in strict(n):
            D[max(x),n].append(x)
    A=defaultdict(F)
    B=defaultdict(F)
    L=defaultdict(F)
    cache={}
    for (h,n),xs in D.items():
        for x in xs:
            for a in (p,1-p,q,1-q):
                for i,v in V(x).items(): A[h,n,a,i]+=v*wt(x,a)
                for i,u in U(x).items(): B[h,n,a,i]+=u*wt(x,a)
    for (h,n),xs in sorted(D.items()):
        for (k,l),ys in sorted(D.items()):
            if h!=k: continue
            for x,y in product(xs,ys):
                v,t=trace(x,y)
                cache[x,y]=v
                require(t==sum(V(x)[i]*U(y)[h-i]+V(y)[i]*U(x)[h-i] for i in range(1,h+1)))
                for a,b in phases: L[h,n,l,a,b]+=v*wt(x,a)*wt(y,b)
    for (h,n,l,a,b),v in list(L.items()):
        r=sum(A[h,n,a,i]*B[h,l,b,h-i]+A[h,l,b,i]*B[h,n,a,h-i] for i in range(1,h+1))
        for m in range(1,h):
            for i in range(1,h-m):
                for down in range(2):
                    j,k=(i,h-m-i) if not down else (m+i,h+1-i)
                    s,t=c(a,j-down),c(b,k-down)
                    for u in range(2*m,n-2*h+1,2):
                        for w in range(2*m,l-2*h+1,2):
                            r-=A[h,n-u,a,j]*A[h,l-w,b,k]*L[m,u,w,s,t]
            # Down excursions have ONE additional endpoint, i=h-m.
            j,k=h,m+1
            for u in range(2*m,n-2*h+1,2):
                for w in range(2*m,l-2*h+1,2):
                    r-=A[h,n-u,a,j]*A[h,l-w,b,k]*L[m,u,w,c(a,j-1),c(b,k-1)]
        if v!=r: raise ArithmeticError((h,n,l,a,b,v,r))
    print('Directly traced loop pairs:',len(cache),'duration/phase coefficients:',sum(bool(v) for v in L.values()))
    print('Independent unequal biases:',p,q,'maximum marginal length:',N)

def algebra():
    import sympy as s
    t,x,r=s.symbols('t x r')
    f=lambda t:t*(1-t)
    require(s.expand(30*s.integrate(f(t)*f(1-x-t),(t,0,1-x))-(1-5*x**2+5*x**3-x**5))==0)
    require(s.integrate((1-2*t)*f(t),(t,0,1))==0)
    M=s.diag(0,-2,-3,-5)+s.Rational(4,15)*s.Matrix([-1,1,1,1])*s.Matrix([[1,5,-5,1]])
    poly=s.factor((M+r*s.eye(4)).det())
    require(s.expand(poly-(r-1)*(r-4)*(r*r-5*r+2))==0)
    print('det(rI+A) =',poly)
    print('All exact checks passed.')
if __name__=='__main__':
    check_coeffs(12,F(1,3),F(2,5))
    algebra()
