"""Check the base-5 and binary digit theorems against PARI factorpadic output (local_factor_degrees.log),
and check identity (4) and the valuation formulas exactly for small N. Reads the committed
local_factor_degrees.log (run_all.py regenerates it first). Exits nonzero on any failure."""
import re
from math import factorial
from fractions import Fraction

def a(k: int) -> int: return factorial(5*k)//factorial(k)**5
def s(n: int, b: int) -> int:
    t = 0
    while n: t += n % b; n //= b
    return t
def sums(degs):
    S = {0}
    for g in degs: S |= {x+g for x in S}
    return S
C5 = {0:{0},1:{0,1},2:{0,2},3:{0,1,2,3},4:{0,1,2,3,4}}
def pred5(N: int) -> set[int]:
    S, r = {0}, 0
    while N: S = {x+c*5**r for x in S for c in C5[N%5]}; N //= 5; r += 1
    return S
def pred2(N: int) -> set[int]:
    bits = [r for r in range(N.bit_length()) if N >> r & 1]
    r0 = 0
    while any((N >> r0) >> i & 1 and (N >> r0) >> (i+2) & 1 for i in range((N >> r0).bit_length())): r0 += 1
    S = {0}
    for r in bits:
        if r >= r0: S |= {x + (1 << r) for x in S}
    return {x+e for x in S for e in range(N % (1 << r0) + 1)}
# 1. valuations and unit part
for k in range(1, 400):
    A = a(k); v5 = s(k, 5)
    assert A % 5**v5 == 0 and (A // 5**v5) % 5 == (-1)**k % 5
    c = s(k,2) + s(4*k,2) - s(5*k,2)            # carries in k + 4k
    v2 = (A & -A).bit_length() - 1
    assert v2 == 3*s(k,2) + c
# 2. identity (4): [D^4 - 5x prod(5D+h)] P_N = -5 a_N prod(5N+h) x^(N+1)
for N in range(0, 60):
    coef = [0]*(N+2)
    for j in range(N+1):
        coef[j] += j**4 * a(j)
        coef[j+1] -= 5*a(j)*(5*j+1)*(5*j+2)*(5*j+3)*(5*j+4)
    rhs = [0]*(N+2); rhs[N+1] = -5*a(N)*(5*N+1)*(5*N+2)*(5*N+3)*(5*N+4)
    assert coef == rhs, N
# 3. local rules vs factorpadic
n = 0
for line in open("local_factor_degrees.log"):
    m = re.match(r"(\d+) .* p2:\[([\d, ]+)\].* p5:\[([\d, ]+)\]", line)
    if not m: continue
    N = int(m.group(1)); n += 1
    o2 = sums(int(x) for x in m.group(2).split(",")); o5 = sums(int(x) for x in m.group(3).split(","))
    assert o5 <= pred5(N), ("base 5", N); assert o2 <= pred2(N), ("binary", N)
assert n == 51, ("expected N = 2..52 in local_factor_degrees.log", n)
print(f"valuations ok (k<400); identity (4) ok (N<60); local rules ok on {n} values of N")
