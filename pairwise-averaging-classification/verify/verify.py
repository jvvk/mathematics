#!/usr/bin/env python3
"""Reproduce the finite checks with one process and a 75 second wall limit.
Run python3 -B verify.py > checks.log. Requires Python 3.9+ on POSIX.
"""
import signal
import sys
signal.signal(signal.SIGALRM, lambda *_: sys.exit("Time limit reached"))
signal.alarm(75)

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import gcd
from random import Random

import averaging as av

if not __debug__:
    sys.exit("Enable assertions")
rng = Random(421671)


def expected(xs):
    # Directly test whether (mean-min)/(gcd of differences) is dyadic.
    # Use the product of denominators as a common scale.
    if len(xs) == 3:
        a,b,c = sorted(xs)
        return a+c == 2*b
    scale = 1
    for v in xs:
        scale *= v.denominator
    vals = [int((F(v)-min(xs))*scale) for v in xs]
    g = gcd(*vals)
    if not g:
        return True
    num = sum(vals)
    den = g * len(vals)
    while den % 2 == 0:
        den //= 2
    return num % den == 0


def replay(xs, moves):
    # Plain Fraction replay on the original positions, no use of the
    # symbolic states, scales, or changing pair names from the solver.
    xs = list(map(F, xs))
    count = 0
    for i,j in moves:
        assert 0 <= i < len(xs) and 0 <= j < len(xs) and i != j
        v = (xs[i]+xs[j])/2
        xs[i] = xs[j] = v
        count += 1
    return xs, count


def check(xs):
    moves = av.solve(xs)
    assert (moves is not None) == expected(xs), xs
    if moves is None:
        return -1
    ys, count = replay(xs, moves)
    assert ys == [sum(map(F,xs))/len(xs)]*len(xs), (xs, count)
    return count


def suite(title, cases):
    yes = no = total = 0
    for xs in cases:
        result = check(xs)
        if result < 0:
            no += 1
        else:
            yes += 1
            total += result
    print(f"{title}: {yes} YES, {no} NO, {total} moves replayed", flush=True)
    return yes, no, total


def worked_example():
    f = av.Frame([(0,1),(2,3),(4,5)],6)
    moves = list(f.reflect(0,1))
    assert [(i+1,j+1) for i,j in moves] == [
        (7,1),(2,3),(4,5), (6,7),(1,2),(3,4), (5,1),(2,6),(7,3)]
    y, _ = replay([1,1,2,2,3,3,-12], moves)
    assert [8*v for v in y] == [2,-13,3,16,2,-13,3]
    print("Worked seven-entry reflection: passed", flush=True)


def linear_tests():
    # For each fixed length and chosen indices this checks entire linear
    # maps, including the grouping of the original labels and the scale.
    tests = 0
    for k in range(3, 22):
        n = 2*k+1
        r = 1
        while pow(2, r, n) != 1:
            r += 1
        i, j, l = rng.sample(range(k),3)
        for h in range(k):
            x = [int(h == i) for i in range(k)]
            z = [v for v in x for _ in range(2)]+[-2*sum(x)]
            for op in ("inverse", "reflect", "shear", "midpoint"):
                frame = av.Frame([(2*m,2*m+1) for m in range(k)],2*k)
                y = x[:]
                if op == "inverse":
                    moves = frame.inverse()
                    y[-1] = -sum(x)
                    for m in range(k-2,-1,-1):
                        y[m] = x[m+1]-y[m+1]
                    scale = 2**(r-1)
                elif op == "reflect":
                    moves = frame.reflect(i,j)
                    y[i] += -2*sum(x)-x[j]
                    scale = 2**r
                elif op == "shear":
                    moves = frame.shear(i,j,l)
                    y[i] += x[j]-x[l]
                    scale = 2**(2*r)
                else:
                    moves = frame.midpoint(i,j)
                    y[i] = F(x[i]+x[j],2)
                    scale = 2**r
                vals, _ = replay(z, moves)
                assert sorted([frame.s]+[a for p in frame.p for a in p]) == list(range(n))
                for m, (a,b) in enumerate(frame.p):
                    assert scale*vals[a] == scale*vals[b] == y[m], (k,h,op)
                assert scale*vals[frame.s] == -2*sum(y)
                tests += 1
    print(f"Basis checks for odd lengths 7 through 43: {tests} passed", flush=True)


def primes(n):
    return [p for p in range(3,n+1,2) if n%p == 0 and all(p%d for d in range(2,p))]


def adversarial(n):
    # First odd prime gives bad initial sums. For each other prime q,
    # arrange a different partner that could destroy nonconstancy mod q.
    ps = primes(n)
    a = [0]*n
    for i, p in enumerate(ps):
        w = n//p
        while w%p == 0:
            w //= p
        a[0] += w
        a[2*i+1] -= w
    return a


def pairing_tests():
    count = 0
    for n in (15,21,30,42,45,63,70,105,210,315,385,1155,2310):
        ps = primes(n)
        for _ in range(20):
            z = adversarial(n)
            if _:
                rng.shuffle(z)
            pairs,s = av.partition(z)
            names = [v for pair in pairs for v in pair] + ([] if s is None else [s])
            assert sorted(names) == list(range(n))
            new = [z[a]+z[b] for a,b in pairs] + ([] if s is None else [2*z[s]])
            assert all(len({v % p for v in new}) > 1 for p in ps)
            count += 1
    print(f"Multiple-prime pairing tests: {count} passed", flush=True)


def random_rationals():
    for n in range(4,20):
        for _ in range(8):
            v = [rng.randrange(-60,61) for i in range(n-1)]
            v.append(-sum(v))
            rng.shuffle(v)
            yield [F(a,35)+F(41,13) for a in v]
        for _ in range(4):
            yield [F(rng.randrange(-20,20),rng.randrange(1,15)) for i in range(n)]


def examples():
    yield [0,0,0,0,5]
    yield [0,1,1,4,9]
    yield [-1,-1,-1,7,-4]
    yield [1,2,-3]
    yield [1,1,2,2,-3,-3]
    yield [0,1,2,3,4,5,6,7,8,9,10,11]
    for k in range(1,81):
        t = F(-1,2)**k
        yield [2,-3,1,5*t/2,5*t/2]
    for n in [15,21,30]:
        yield adversarial(n)
    for k in [3,4,5]:
        for a,d in [(2**60+1,1), (2**20,-1), (-17,128), (19,25), (2**40+13,-3)]:
            v = [a,a+d]+[a]*(k-2)
            yield [x for x in v for _ in range(2)]+[-2*sum(v)]


def baseline_11():
    """Reproduce the earlier subtraction-only construction on 1..10,-55.

    This is just a comparison with the first prototype. The proof and
    primary solver use the simpler reflection and binary reduction.
    """
    f = av.Frame([(i,i+1) for i in range(0,10,2)],10)
    yield from f.p

    def triple(a,b,c):
        # Add (x_c-x_a)(e_a-e_b+e_c).
        order = [a,b,c]+[i for i in range(5) if i not in (a,b,c)]
        f.gather(order)
        yield from f.path()
        f.p[1],f.p[2] = f.p[2],f.p[1]
        yield from f.inverse()
        f.p[0],f.p[2] = f.p[2],f.p[0]
        f.scatter(order)

    def add(i,j,h):
        order = [i]+[a for a in range(5) if a not in (i,j,h)]+[j,h]
        f.gather(order)
        yield from f.inverse()
        yield from triple(2,3,4)
        yield from f.path()
        yield from triple(3,2,4)
        yield from triple(4,0,3)
        f.scatter(order)
        x[i] += x[j]-x[h]

    def swap(i, j):
        f.p[i], f.p[j] = f.p[j], f.p[i]
        x[i], x[j] = x[j], x[i]

    def reduce():
        for j in range(2,5):
            while x[j] != x[0]:
                a,b = x[1]-x[0], x[j]-x[0]
                if abs(a) < abs(b):
                    swap(1,j)
                elif a*b > 0:
                    yield from add(1,0,j)
                else:
                    yield from add(1,j,0)

    x = [3,7,11,15,19]
    yield from reduce()
    swap(1,4)
    yield from f.path()
    x = [x[0]-2*sum(x)]+[a+b for a,b in zip(x,x[1:])]
    yield from reduce()
    assert x == [-35,-34,-35,-35,-35]
    for _ in range(35):
        yield from add(2,1,0)
    swap(0,2)
    yield from reduce()
    yield from av.finish(f.p[1],f.p[0],f.s)


def main():
    worked_example()
    linear_tests()
    pairing_tests()
    results = [
        suite("Nondecreasing lists, lengths 1..9, alphabet 0..6",
          (x for n in range(1,10) for x in combinations_with_replacement(range(7),n))),
        suite("Ordered lists, lengths 1..7, alphabet -1..1",
          (x for n in range(1,8) for x in product(range(-1,2),repeat=n))),
        suite("Centered double pairs and triple pairs, parameters -40..40",
          (x for a,b in product(range(-40,41),repeat=2)
           for x in ([a,a,b,b,-2*a-2*b],[a,a,b,b,-a-b,-a-b]))),
        suite("Seeded rational cases", random_rationals()),
        suite("Special examples and large inputs", examples())
    ]
    yes, no, total = map(sum, zip(*results))
    print(f"Five suites: {yes+no} cases, {yes} YES, {no} NO, {total} moves replayed", flush=True)
    xs = [1,2,3,4,5,6,7,8,9,10,-55]
    old, old_count = replay(xs, baseline_11())
    assert old == [0]*11
    print("Moves on", xs, "prototype", old_count, "current", check(xs), flush=True)
    print("PASS", flush=True)


if __name__ == "__main__":
    main()
