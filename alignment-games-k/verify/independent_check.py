"""Independent check (written by Codex, OpenAI; shares no code with certificate.py). Needs numpy and scipy."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from random import Random
import numpy as np
from scipy.optimize import linprog


def fill(v, caps, mass):
    for i, cap in caps:
        z = min(cap, mass)
        v[i] += z
        mass -= z
    assert mass == 0


def construct(c, k):
    """Enumerate rational breakpoints and solve the two capacity intervals."""
    n = len(c)
    asc = sorted(c)
    ts = {F(0), *c}
    harmonic = F(0)
    for l, cost in enumerate(c, 1):
        harmonic += 1 / cost
        for j in range(k + 1):
            t = F(l - 2*k + 2*j) / harmonic
            if 0 <= t <= c[0]:
                ts.add(t)
    for t in sorted(ts):
        hi = [i for i in range(n) if c[i] > t]
        ge = [i for i in range(n) if c[i] >= t]
        if not ge:
            continue
        low_s, high_s = F(0), t
        if hi:
            low_s = max(low_s, F(len(hi) - 2*k) / sum(1/c[i] for i in hi))
        high_s = min(high_s, F(len(ge) - 2*k) / sum(1/c[i] for i in ge))
        phi = sum((1 - t/c[i])/2 for i in hi)
        r = k - phi
        if not 0 <= r <= n:
            continue
        if r.denominator == 1:
            j = int(r)
            lo = asc[j-1] if j else F(0)
            up = asc[j] if j < n else sum(c)
        else:
            lo = up = asc[r.numerator // r.denominator]
        low_s, high_s = max(low_s, lo), min(high_s, up)
        if low_s > high_s:
            continue
        s = (low_s + high_s)/2
        x, y = [F(0)]*n, [F(0)]*n
        for i in hi:
            x[i], y[i] = (1 - t/c[i])/2, (1 - s/c[i])/2
        fill(y, [(i, (1-s/c[i])/2) for i in range(n) if c[i] == t], k-sum(y))
        for i in range(n):
            if c[i] < s:
                x[i] = F(1)
        fill(x, [(i, F(1)) for i in range(n) if c[i] == s], k-sum(x))
        return s, t, x, y
    raise AssertionError(('no levels found', c, k))


def certificate(c, k, strategy=None):
    s, t, x, y = strategy or construct(c, k)
    n = len(c)
    assert 0 <= s <= t
    assert sum(x) == sum(y) == k
    assert all(0 <= z <= 1 for z in x+y)
    for i, cost in enumerate(c):
        if cost > t:
            assert x[i] == (1-t/cost)/2 and y[i] == (1-s/cost)/2
        elif cost == t and s < t:
            assert x[i] == 0 and 0 <= y[i] <= (1-s/cost)/2
        elif cost == s:
            assert y[i] == 0
        elif cost < s:
            assert x[i] == 1 and y[i] == 0
        else:
            assert x[i] == y[i] == 0
    a = [c[i]*(1-2*x[i]) for i in range(n)]
    b = [c[i]*(1-2*y[i]) for i in range(n)]
    upper = sum(c[i]*x[i] for i in range(n)) + sum(sorted(a, reverse=True)[:k])
    lower = sum(c[i]*y[i] for i in range(n)) + sum(sorted(b)[:k])
    payoff = sum(c[i]*(x[i]+y[i]-2*x[i]*y[i]) for i in range(n))
    formula1 = sum(c[i]*x[i] for i in range(n)) + k*t
    q = [i for i in range(n) if c[i] < s]
    formula2 = sum(c[i]*y[i] for i in range(n)) + sum(c[i] for i in q) + (k-len(q))*s
    assert upper == lower == payoff == formula1 == formula2, (c, k, s, t)
    return payoff


def matrix_value(c, k):
    sets = [set(h) for h in combinations(range(len(c)), k)]
    a = np.array([[float(sum(c[i] for i in h ^ s)) for s in sets] for h in sets])
    m = len(sets)
    result = linprog(np.r_[np.zeros(m), 1.],
                     A_ub=np.c_[a, -np.ones(m)], b_ub=np.zeros(m),
                     A_eq=np.array([np.r_[np.ones(m), 0.]]), b_eq=[1.],
                     bounds=[(0, None)]*m+[(None, None)], method='highs')
    assert result.success, result.message
    return result.fun


def source_k1_value(c):
    n = len(c)
    if n == 2:
        return sum(c)/2
    m = max(m for m in range(2, n) if sum(1/z for z in c[:m]) >= F(m-2)/c[-1])
    if m == n-1:
        return sum(c)/2 - F((n-2)**2)/(2*sum(1/z for z in c))
    return -F(m-2)*(c[-1]+c[m])/2 + sum(z+c[m]*c[-1]/z for z in c[:m])/2


def main():
    total = lpcount = sourcecount = 0
    specialcount = freecount = 0
    maxerr = 0.
    for n in range(2, 11):
        for costs in combinations_with_replacement(range(1, 6), n):
            c = tuple(map(F, reversed(costs)))
            for k in range(1, n//2+1):
                strategy = construct(c, k)
                value = certificate(c, k, strategy)
                total += 1
                harmonic = sum(1/z for z in c)
                if F(n-2*k)/harmonic <= c[-1]:
                    assert value == sum(c)/2 - F((n-2*k)**2)/(2*harmonic)
                    specialcount += 1
                s, t, _, _ = strategy
                if s not in c and t not in c:
                    high = [z for z in c if z > t]
                    l, j = len(high), sum(z < s for z in c)
                    hh = sum(1/z for z in high)
                    assert s == F(l-2*k)/hh
                    assert t == F(l-2*k+2*j)/hh
                    assert value == sum(high)/2 + sum(z for z in c if z < s) - F((l-2*k)*(l-2*k+2*j))/(2*hh)
                    freecount += 1
                if k == 1:
                    assert value == source_k1_value(c)
                    sourcecount += 1
                if n <= 7 and max(c) <= 4:
                    err = abs(matrix_value(c, k)-float(value))
                    maxerr = max(maxerr, err)
                    assert err < 1e-8
                    lpcount += 1
    print(f'exhaustive weights in {{1,2,3,4,5}}, sorted, 2<=n<=10, all 1<=k<=n/2: {total} exact certificates; failures=0', flush=True)
    print(f'independent full pure-strategy matrix LPs, weights in {{1,2,3,4}}, 2<=n<=7: {lpcount}; max abs error={maxerr:.3g}', flush=True)
    print(f'k=1 source Theorem 11 exact value comparisons: {sourcecount}; failures=0', flush=True)
    print(f'auxiliary formula checks: full-support={specialcount}, free-level={freecount}; failures=0', flush=True)
    rng = Random(20261129)
    count = 0
    for _ in range(500):
        n = rng.randrange(2, 13)
        c = tuple(sorted((F(rng.randrange(1, 101), rng.randrange(1, 21)) for _ in range(n)), reverse=True))
        for k in range(1, n//2+1):
            certificate(c, k)
            count += 1
    print(f'seed=20261129, 500 rational vectors, 2<=n<=12, all k: {count} exact certificates; failures=0', flush=True)
    edgecount = 0
    for n in range(2, 13):
        vectors = [[F(1)]*n, [F(2)]*n, [F(10)**(6*i) for i in range(n)],
                   [F(1)]*(n-1)+[F(1,10**30)], [F(10**30)]+[F(1)]*(n-1)]
        for cc in vectors:
            c = tuple(sorted(cc, reverse=True))
            for k in range(1, n//2+1):
                certificate(c, k)
                edgecount += 1
    for eps in [F(-1,10**30), F(0), F(1,10**30)]:
        certificate((F(6),F(3),F(2),F(1)+eps), 1)
        edgecount += 1
    print(f'equal, extreme-ratio, half-cardinality, and threshold +/- 10^-30 cases: {edgecount} exact certificates; failures=0', flush=True)
    for n in range(2, 13):
        for k in range(1, n//2+1):
            for d in (F(1), F(2), F(7,3)):
                assert certificate((d,)*n, k) == 2*d*k*(n-k)/n
    print('equal weights d in {1,2,7/3}: V = 2dk(n-k)/n; failures=0', flush=True)
    c = (F(10), F(10), F(10), F(1))
    x, y = [F(0),F(0),F(0),F(1)], [F(1,3),F(1,3),F(1,3),F(0)]
    print('tied k=1 example with j=1: c=(10,10,10,1), s=2, t=10, x=(0,0,0,1), y=(1/3,1/3,1/3,0); j=1; exact V='+str(certificate(c,1,(F(2),F(10),x,y))), flush=True)
    c = (F(3),)*3+(F(1),)*4
    for t in [F(1), F(3,2), F(2), F(5,2), F(3)]:
        x = [(1-t/F(3))/2]*3+[F(0)]*4
        fill(x, [(i,F(1)) for i in range(3,7)], 1-sum(x))
        assert certificate(c,1,(F(1),t,x,[F(1,3)]*3+[F(0)]*4)) == 4
    print('author nonunique-level example: s=1, t in {1,3/2,2,5/2,3}; exact V=4 throughout', flush=True)


if __name__ == '__main__':
    main()
