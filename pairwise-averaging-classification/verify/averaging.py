#!/usr/bin/env python3
"""Exact decision and forward construction for finite pairwise averaging.

Import possible(xs) or solve(xs). solve returns None for impossible inputs,
otherwise a lazy iterator of pairs of zero-based positions. Command-line
execution has a wall-clock limit, default 30 seconds. No external packages.
"""
import argparse
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
import signal
import sys


def prepare(xs):
    """Return centered integer data, or None if no sequence exists."""
    xs = list(map(Fraction, xs))
    n = len(xs)
    if not n:
        raise ValueError("at least one number required")
    diffs = [v - xs[0] for v in xs]
    denom = lcm(*(v.denominator for v in diffs))
    z = [int(v * denom) for v in diffs]
    g = gcd(*z)
    if not g:
        return z
    z = [v // g for v in z]
    mean = Fraction(sum(z), n)
    d = mean.denominator
    if d & (d - 1):
        return None
    centered = [d * v - mean.numerator for v in z]
    if n == 3 and 0 not in centered:
        return None
    return centered


def possible(xs):
    return prepare(xs) is not None


def solve(xs):
    z = prepare(xs)
    return None if z is None else _solve(z)


def odd_primes(n):
    while n % 2 == 0:
        n //= 2
    p = 3
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 2
    if n > 1:
        yield n


def partition(z):
    """Plan a matching without losing nonconstancy at any odd prime of n."""
    n = len(z)
    k = n // 2
    pairs = [(2*i, 2*i+1) for i in range(k)]
    s = n-1 if n % 2 else None
    primes = set(odd_primes(n))

    def bad():
        sums = [z[i]+z[j] for i, j in pairs]
        if s is not None:
            sums.append(2*z[s])
        return {p for p in primes if all((v-sums[0]) % p == 0 for v in sums)}

    failed = bad()
    while failed:
        p = min(failed)
        i = next(h for h, (a, b) in enumerate(pairs) if (z[a]-z[b]) % p)
        a, b = pairs[i]
        for j, (c, d) in enumerate(pairs):
            if i == j:
                continue
            # Exchange with c, choosing the member of i that differs from c.
            pairs[i] = (c, b) if (z[a]-z[c]) % p else (a, c)
            pairs[j] = (a, d) if (z[a]-z[c]) % p else (b, d)
            now = bad()
            if now < failed:
                failed = now
                break
            pairs[i], pairs[j] = (a, b), (c, d)
        else:
            raise AssertionError("pairing lemma violated")
    return pairs, s


def _solve(z):
    n = len(z)
    if not any(z):
        return
    if n <= 3:
        a, b = [i for i in range(n) if z[i]]
        yield a, b
        return
    pairs, s = partition(z)
    yield from pairs
    x = [z[i]+z[j] for i, j in pairs]
    if n == 5:
        yield from five(x, pairs, s)
    elif n == 6:
        yield from six(x, pairs)
    elif n % 2 == 0:
        for a, b in _solve(x):
            yield from zip(pairs[a], pairs[b])
    else:
        yield from odd(x, Frame(pairs, s))


def finish(nonzero, zero, s):
    yield s, zero[0]
    yield nonzero[0], s
    yield nonzero[1], zero[0]


def five(x, pairs, s):
    a, b = x
    P, Q = pairs
    while a and b:
        if abs(a) < abs(b):
            a, b, P, Q = b, a, Q, P
        if a*b < 0:
            yield P[0], Q[0]
            yield P[1], s
            P, Q, s = (P[0], Q[0]), (P[1], s), Q[1]
            a, b = a+b, -a-2*b
        else:
            yield P[0], s
            yield P[0], Q[0]
            yield s, P[1]
            P, Q, s = (P[0], Q[0]), (s, P[1]), Q[1]
            a, b = a, 2*b-a
    if a:
        yield from finish(P, Q, s)
    else:
        yield from finish(Q, P, s)


def six_change(P, Q, R):
    """Return four moves and new pairs for (-2a,b,2a-b)."""
    a, A = P
    b, B = Q
    c, C = R
    return [(b,c), (a,C), (B,a), (A,C)], [(b,c), (B,a), (A,C)]


def six(x, pairs):
    while 0 not in x:
        i, j = next((i, j) for i, j in combinations(range(3), 2) if x[i]*x[j] > 0)
        if abs(x[i]) > abs(x[j]):
            i, j = j, i
        h = 3-i-j
        a, b = x[i], x[j]
        ops, pairs = six_change(pairs[i], pairs[j], pairs[h])
        yield from ops
        x = [-2*a, b, 2*a-b]
    P, Q = [pair for v, pair in zip(x, pairs) if v]
    yield from zip(P, Q)


class Frame:
    """The original position labels of k equal pairs and one singleton.

    Each method yields actual moves, updating the grouping of the labels.
    Only symbolic integer parameters are used outside the frame.
    """
    def __init__(self, pairs, singleton):
        self.p = list(pairs)
        self.s = singleton
        self.k = k = len(pairs)
        n = 2*k+1

        def slot(a):
            return min(a % n, (-a) % n) - 1

        def orders(d):
            return ([slot(2*i*d) for i in range(1,k+1)],
                    [slot((2*i-1)*d) for i in range(1,k+1)])

        self.inputs, self.outputs = orders(1)
        self.factors = []
        d = 2
        while d != 1:
            self.factors.append(orders(d))
            d = 2*d % n

    def gather(self, order):
        self.p = [self.p[i] for i in order]

    def scatter(self, order):
        old = self.p[:]
        for i, j in enumerate(order):
            self.p[j] = old[i]

    def path(self):
        last = self.s
        for i, (a, b) in enumerate(self.p):
            yield last, a
            self.p[i] = last, a
            last = b
        self.s = last

    def inverse(self):
        self.scatter(self.outputs)
        for ins, outs in self.factors:
            self.gather(ins)
            yield from self.path()
            self.scatter(outs)
        self.gather(self.inputs)

    def reflect(self, i, j):
        # R_ij replaces x_i by x_i + s - x_j.
        order = [i,j] + [h for h in range(self.k) if h not in (i,j)]
        self.gather(order)
        yield from self.path()
        self.p[0], self.p[1] = self.p[1], self.p[0]
        yield from self.inverse()
        self.scatter(order)

    def shear(self, target, plus, minus):
        yield from self.reflect(target, plus)
        yield from self.reflect(target, minus)

    def midpoint(self, i, j):
        yield from self.reflect(i, j)
        a, b = self.p[i]
        yield self.s, a
        self.s, self.p[i] = b, (self.s, a)


def odd(x, frame):
    """Binary Euclidean algorithm followed by bisection on integers."""
    g = gcd(*x)
    x = [v//g for v in x]
    k = len(x)

    def swap(i, j):
        x[i], x[j] = x[j], x[i]
        frame.p[i], frame.p[j] = frame.p[j], frame.p[i]

    def add(i, j, h):
        yield from frame.shear(i, j, h)
        x[i] += x[j]-x[h]

    def halve(i, j):
        assert (x[i]-x[j]) % 2 == 0
        yield from frame.midpoint(i, j)
        x[i] = (x[i]+x[j])//2

    def reduce_differences():
        # Anchor x[0]. Keep the odd part of the gcd of the differences.
        for j in range(2, k):
            while x[j] != x[0]:
                a, b = x[1]-x[0], x[j]-x[0]
                if not a:
                    swap(1, j)
                elif a % 2 == 0:
                    yield from halve(1, 0)
                elif b % 2 == 0:
                    yield from halve(j, 0)
                else:
                    # Both odd. Reduce the one of greater absolute value.
                    if abs(a) < abs(b):
                        swap(1, j)
                    if a*b > 0:
                        yield from add(1, 0, j)
                    else:
                        yield from add(1, j, 0)
                    if x[1] != x[0]:
                        yield from halve(1, 0)
        while x[1] != x[0] and (x[1]-x[0]) % 2 == 0:
            yield from halve(1, 0)

    def introduce_singleton():
        # x[2] == x[0] so reflection replaces x[2] by the singleton.
        assert x[2] == x[0]
        yield from frame.reflect(2, 0)
        x[2] = -2*sum(x)

    # Prefer a small base and, if available, a zero.
    swap(0, min(range(k), key=lambda i: abs(x[i])))
    yield from reduce_differences()
    if abs(x[1]-x[0]) != 1:
        yield from introduce_singleton()
        yield from reduce_differences()
    assert abs(x[1]-x[0]) == 1 and x[2] == x[0]
    if x[0]:
        if x[1] != 0:
            yield from introduce_singleton()
            # Endpoints x[0] and x[2] straddle zero, x[1] is a unit away
            # from x[0]. Keep that unit available through bisection.
            assert x[0]*x[2] < 0
            while x[2] != 0:
                if abs(x[0]) > abs(x[2]):
                    yield from add(1, 2, 0)
                    swap(0, 2)
                if (x[2]-x[0]) % 2:
                    if x[2]*(x[1]-x[0]) > 0:
                        yield from add(2, 0, 1)
                    else:
                        yield from add(2, 1, 0)
                yield from halve(2, 0)
                assert x[0]*x[2] <= 0
            swap(0, 2)
        else:
            swap(0, 1)
        yield from reduce_differences()
    assert abs(x[1]) == 1 and sum(map(abs,x)) == 1
    yield from finish(frame.p[1], frame.p[0], frame.s)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("values", nargs="+", help="integers or fractions (use -- before negative fractions)")
    parser.add_argument("--moves", action="store_true", help="emit one-based index pairs")
    parser.add_argument("--seconds", type=int, default=30)
    args = parser.parse_args()
    if args.seconds <= 0:
        parser.error("--seconds must be positive")
    signal.alarm(args.seconds)
    moves = solve(args.values)
    if moves is None:
        print("NO")
        return
    print("YES")
    if args.moves:
        count = 0
        for i, j in moves:
            print(i+1, j+1)
            count += 1
        print(f"{count} moves", file=sys.stderr)


if __name__ == "__main__":
    signal.signal(signal.SIGALRM, lambda *_: sys.exit("Time limit reached. Output may be incomplete."))
    signal.alarm(30)
    main()
