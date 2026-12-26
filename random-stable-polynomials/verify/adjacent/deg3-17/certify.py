"""Integer and rational certificate. Run python3 -B certify.py"""
import sys
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement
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

def sphere_integral(n,a,b,A):
    # Bound integral over w. Lines in X = sqrt(1-w^2).
    M = 8192
    lines = [(0,0)]
    for i in range(M):
        u = root_up(A*A*F(i+1,M)**(b+1),2)
        v = F(3,4)*(root_up(F(2*i,M+i)**n,2)-F(1,D))
        # upper envelope of u*X - v, slopes increasing
        while len(lines)>1:
            r,s = lines[-2]
            p,q = lines[-1]
            if (q-s)*(u-p) < (v-q)*(p-r):
                break
            lines.pop()
        assert u>lines[-1][0]
        lines.append((u,v))
    I = 0
    e = 5*n-4*a-8
    assert e>=0
    for i in range(M):
        z = 1-F(i,M)**2
        X = root_up(z,2)
        while len(lines)>1:
            p,q = lines[-1]
            r,s = lines[-2]
            if p*X-q > r*X-s:
                break
            lines.pop()
        p,q = lines[-1]
        H = p*X-q
        I += ((i+1)**a-i**a)*root_up(z**e*H**10,8)
    return I/M**a

def excess(n):
    lo,hi = F(314159,100000),F(314160,100000)
    total = 0
    for s in (0,1):
        a,b = (n//2,(n-1)//2)[::1-2*s]
        A = root_up(2**(n-1)*gamma2(a+1,hi)*gamma2(b+1,hi)/
                    (4*lo*gamma2(n,lo)),2)
        I = sphere_integral(n,a,b,A)
        u,v = s,b+1-a-s
        G = lambda i: fac(i-1)
        S = F(4**(a+3*a*(a-1)+5*(u+v)*a+5*u*v),fac(a)*fac(b)**5)
        for j in range(a):
            S *= F(G(1+5*u+3*j)*G(1+5*v+3*j)*G(1+3*(j+1)),
                   G(2+5*(u+v)+3*(a+j-1))*G(4))
        ball2 = hi**a/gamma2(a+2,lo)
        if n%2==0 and s==0:
            ball2 *= 2
        total += root_up(S*I**4*ball2**2,5)/2**(n//2)
    return total

def weights(n,h,even):
    # Composite Simpson with step 1/M. Returns bounds scaled by D.
    M = 8192
    power = n+2*h
    J = (n-1)//2 if even else n//2
    sums = [[0]*(2*h+1) for _ in range(J)]
    for i in range(-M,M+1):
        mult = 1 if abs(i)==M else 4 if i%2 else 2
        R = 10*M*M
        g = R+10*i*i+(M*i if even else 0)
        # floor of D * (1 + even*t) / (1 + t^2 + even*t/10)^(power/2)
        base = isqrt((D*(M+i if even else M))**2*R**power//(M*M*g**power))
        for row in sums:
            term = base
            for k in range(2*h+1):
                row[k] += mult*term
                term = term*i//M
            base = base*(M*M-i*i)//(M*M)
    error = 100 + (D*2*24*32**4*32)//(180*M**4)
    result = {}
    for l,row in enumerate(sums):
        j = 2*l+(2 if even else 1)
        for k,z in enumerate(row):
            y = z//(3*M)
            result[j,k] = (0,0) if not even and k%2 else (y-error,y+error)
    return result

def moment(n,h):
    W = weights(n,h,False) | weights(n,h,True)
    @cache
    def rec(j,tup):
        if j==0:
            return D,D
        lo = hi = 0
        for mask in range(1<<(2*h)):
            k = mask.bit_count()
            if j%2 and k%2:
                continue
            a = tuple(sorted(j-i if (mask>>l)&1 else i for l,i in enumerate(tup)))
            if a and a[-1]==j:
                continue
            x,y = W[j,k]
            u,v = rec(j-1,a)
            vals = x*u,x*v,y*u,y*v
            lo += min(vals)
            hi += max(vals)
        return lo//D,-((-hi)//D)
    low = high = 0
    for indices in combinations_with_replacement(range(n),h):
        m = fac(h)//prod(fac(indices.count(i)) for i in set(indices))
        a,b = rec(n-1,tuple(j for i in indices for j in (i,i)))
        low += m*a
        high += m*b
    rec.cache_clear()
    return F(low,D),F(high,D)

def lower(n):
    if n<16:
        H = [1+F(n,2),-F(n,2)]
    else:
        r,s = F(49,50),F(5,3)
        x,y = r*r,s*s
        a = r**(-n)
        b = -F(n,2)*a/x
        c = (s**(-n)-a-b*(y-x))/(y-x)**2
        d = (-F(n,2)*s**(-n)/y-b-2*c*(y-x))/(y-x)**2
        # a+b*(z-x)+c*(z-x)^2+d*(z-x)^2*(z-y)
        H = [a-b*x+c*x*x-d*x*x*y,b-2*c*x+d*(x*x+2*x*y),c-d*(2*x+y),d]
    return sum(h*moment(n,i)[h<0] for i,h in enumerate(H))

if __name__=='__main__':
    print("n  floor(10^9 lower)  ceil(10^9 excess)  ceil(1000 ratio_bound)")
    done = []
    for n in range(3,18):
        L = lower(n)
        U = excess(n)
        ceil = lambda x: -((-x)//1)
        print(n,L*10**9//1,ceil(U*10**9),ceil(750+1000*U/L),flush=True)
        # Theorem 4(a): q_n/q_(n-1) <= 3/4 + U/L <= 39/40, i.e. 40U <= 9L (exact rationals)
        if not 40*U <= 9*L:
            print(f"FAIL: degree {n}: bound 3/4 + U/L exceeds 39/40", flush=True)
            sys.exit(1)
        done.append(n)
    if done != list(range(3,18)):
        print("FAIL: degrees 3-17 not all certified", flush=True)
        sys.exit(1)
