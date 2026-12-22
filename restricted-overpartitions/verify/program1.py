"""The finite computation of Section 5 of the paper, first program (written by Codex). Python 3.8+, standard library only.
All series have coefficients 0..N. Matrices act on row vectors.
Run with python3 program1.py (without -O).
"""
from small import coeff

def check(p, mu, d):
    m = p**3
    L = d*(p+3)
    N = p*L
    one = [1] + [0]*N
    def product(*factors):
        a = factors[0]
        for b in factors[1:]:
            c = [0]*(N+1)
            for i,x in enumerate(a):
                if x:
                    for j,y in enumerate(b[:N+1-i]):
                        c[i+j] += x*y
            a = [x%m for x in c]
        return a
    def power(a,k):
        if k < 0:
            assert a[0] == 1
            b = [1]
            for i in range(1,N+1):
                b.append(-sum(x*y for x,y in zip(a[1:i+1],reversed(b)))%m)
            return power(b,-k)
        if k == 0: return one
        if k == 1: return a
        t = power(a,k//2)
        return product(t,t,a) if k%2 else product(t,t)
    def euler(j):
        a = [0]*(N+1)
        for i in range(-N,N+1):
            n = j*i*(3*i-1)//2
            if n <= N: a[n] = (-1)**(i%2)
        return a
    def shift(a):
        return [0]+a[:-1]
    f = euler(1)
    B = product(euler(p),power(f,-p))
    y = shift(power(product(euler(p),power(f,-1)),24//(p-1)))
    # e_1 = B^(1+2a) H_i.
    if p == 13:
        T = one.copy()
        for i in range(1,N+1,2):
            for j in range(i,N+1,i):
                T[j] += 24*i
        X = product(T,T)
        Y = shift(product(power(euler(2),16),power(f,-8)))
        common = shift(product(power(f,8),power(euler(2),8),T))
    else:
        def theta2(j):
            a = one.copy()
            for i in range(1,N+1):
                if i*i*j > N: break
                a[i*i*j] = 2
            return product(a,a)
        X,Z = theta2(1),theta2(2)
        Y = [x-z for x,z in zip(X,Z)]
        common = product(X,Z,Y,[x-2*z for x,z in zip(X,Z)])
    common = product(common,power(B,1+24//(p-1)))
    block = [product(common,power(X,d-1-i),power(Y,i)) for i in range(d)]
    basis = []
    for r in range(1,p+4):
        if r > 1: block = [product(y,b) for b in block]
        basis.extend(block)
    def solve(size,mod,rows):
        # Gauss-Jordan on [basis transpose | targets transpose]
        A = [[b[i]%mod for b in basis[:size]]+[row[i-1]%mod for row in rows]
             for i in range(1,size+1)]
        for i in range(size):
            j = next(j for j in range(i,size) if A[j][i]%p)
            A[i],A[j] = A[j],A[i]
            u = pow(A[i][i],-1,mod)
            A[i] = [u*x%mod for x in A[i]]
            for j,row in enumerate(A):
                if j != i and row[i]:
                    A[j] = [(x-row[i]*z)%mod for x,z in zip(row,A[i])]
        return list(zip(*(row[size:] for row in A)))
    M = solve(L,m,[b[p::p] for b in basis[:p*d]])
    def valuation(x):
        return sum(x%p**j==0 for j in (1,2,3))
    print('p =',p,'   q through',N,'   size',L)
    print('r : minimum block valuations capped at 3')
    for r in range(1,p+1):
        values = []
        for s in range(1,p+4):
            v = min(valuation(x) for row in M[(r-1)*d:r*d]
                    for x in row[(s-1)*d:s*d])
            values.append(v)
            if s <= r+3 and (r,s) != (1,1):
                assert v+r//2 >= 1+s//2
        print('%2d'%r, *values)
    A = [[x%p for x in row[:d]] for row in M[:d]]
    def action(v):
        return [sum(x*y for x,y in zip(v,col))%p for col in zip(*A)]
    print('A mod',p)
    for row in A: print(*row)
    if p == 13: assert not any(map(any,A))
    assert not any(any(action(row)) for row in A)
    counts = coeff(p,mu,8*p*d-1)
    target = counts[4*p-1::4*p]
    initial, = solve(2*d,p*p,[target])
    print('initial coordinates mod',p*p, initial)
    assert all(x%p==0 for x in initial) and not any(initial[d:])
    v = [x//p for x in initial[:d]]
    print('v =',v,'   v A =',action(v))
    assert not any(action(v))
    print('PASS')
if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    check(13,2,3)
    check(7,4,12)
