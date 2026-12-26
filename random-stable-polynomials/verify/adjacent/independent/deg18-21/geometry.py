from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from sympy import cyclotomic_poly,rem,Symbol
def mul(A,B):
    C=[0]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B): C[i+j]+=x*y
    return C
def endpoints(n,s):
    if n%2:return [1,1-2*s]
    return [1,0,-1] if s else [1]
N=0
for n in range(3,22):
 for s in (0,1):
    a=(n-s)//2
    b=n-1-a
    grid=[F(-2)+F(1,10**7)]+[F(4*i,a+1)-2 for i in range(1,a+1)]+[F(2)-F(1,10**7)]
    for y in combinations(grid,a):
        Y=[-2]*s+list(y)+[2]*(b+1-a-s)
        f=endpoints(n,s)
        for v in y:f=mul(f,[1,v,1])
        g=[x*F(n-2*i,n) for i,x in enumerate(f)]
        assert sum(t*t for t in g[1:-1])<=F(n-2,n)**2*sum(t*t for t in f[1:-1])
        # g = endpoint factors times z^b (-1)^b Q(-z-1/z)
        R=g[:]
        A=endpoints(n,1-s)
        Q=[]
        for k in range(b,-1,-1):
            t=R[b-k]*(-1)**(b+k)
            Q.append(t)
            col=A
            for _ in range(k):col=mul(col,[1,0,1])
            for i,x in enumerate(col):R[b-k+i]-=t*x*(-1)**(b+k)
        assert not any(R) and Q[0]==1
        for i,v in enumerate(Y):
            val=0
            for t in Q:val=t+val*v
            assert val*(-1)**(b-i)>0
        N+=1
print('derivative centers with alternating signs',N)
# 4*||L||^2 using a primitive 2n-th root of unity
N=0
X=Symbol('X')
for n in range(18,22):
 for k in range(1,n):
    s=k%2
    a=(n-s)//2
    val=sum(2 if n==2*j else 2+(-1)**s*(X**((k*(n-2*j))%(2*n))+X**((-k*(n-2*j))%(2*n))) for j in range(1,a+1))
    assert rem(val-(n-2),cyclotomic_poly(2*n,X),X)==0
    N+=1
print('interior extremum norms',N)
N=E=0
for j in range(1,9):
 for seq in product((-1,0,1),repeat=j-1):
    P=[1]
    for v in seq:
        A=P+[0]
        P=[2*x+v*y for x,y in zip(A,A[::-1])]
    A=P+[0]
    for t in (-2,-1,0,1,2):
        B=[2*x+t*y for x,y in zip(A,A[::-1])]
        assert [2*x-t*y for x,y in zip(B,B[::-1])]==[(4-t*t)*x for x in A]
        if abs(t)==2:
            E+=1
            assert abs(B[-1])==B[0]
        N+=1
print('Schur inverse identities',N,'boundary',E)
