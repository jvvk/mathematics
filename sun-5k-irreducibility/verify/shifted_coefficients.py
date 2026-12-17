"""Coefficients of 3125^N P_N((1-y)/3125) = sum_j (-1)^j T_{N,j} y^j and their factor structure."""
from math import comb, factorial, gcd
from sympy import factorint
import sys
def a(k): return factorial(5*k)//factorial(k)**5
B=3125
N=int(sys.argv[1]) if len(sys.argv)>1 else 12
A=[a(k) for k in range(N+1)]
T=[sum(A[k]*B**(N-k)*comb(k,j) for k in range(j,N+1)) for j in range(N+1)]
g=0
for t in T: g=gcd(g,t)
print("N",N,"content",factorint(g))
for j in range(N+1):
    r=T[j]//g
    print(j, factorint(r) if r<10**60 else ("big", {p:e for p,e in factorint(r, limit=10**5).items() if p<10**5}))
