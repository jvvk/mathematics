#!/usr/bin/env python3
"""Independent exhaustive checker of inverse.tex; Python 3.11+, stdlib only.

No imported project code, floating point, or numerical approximations. Immutable
tuples represent the literal inductive definitions. Enumerators never use a
coefficient formula to produce objects. Series arithmetic is a separate oracle.
Run: python3 codex_check.py [--max-n N] [--series-degree N]
"""
import argparse
from functools import cache
from itertools import product
import sys
from time import perf_counter

if not __debug__:
    sys.exit('FAIL: assertions disabled; do not run with python -O')
if sys.version_info < (3, 11):
    sys.exit('FAIL: Python 3.11+ required')


def check(condition, message):
    assert condition, message


def mul(a, b, d):
    out = [0] * (d + 1)
    for i, x in enumerate(a[:d + 1]):
        if x:
            for j, y in enumerate(b[:d + 1 - i]):
                if y:
                    out[i + j] += x * y
    return out


def compose(a, b, d):
    check(b[0] == 0, 'composition requires zero constant term')
    out, power = [0] * (d + 1), [1] + [0] * d
    for x in a[:d + 1]:
        if x:
            out = [u + x * v for u, v in zip(out, power)]
        power = mul(power, b, d)
    return out


def solve_phi(c, d, sign=1):
    f = [0, 1] + [0] * (d - 1)
    for _ in range(d):
        tail = compose(c, [0] + f[:d], d)
        f = [sign * x + (i == 1) for i, x in enumerate(tail)]
    return f


@cache
def splits(total, length):
    if length == 0:
        return ((),) if total == 0 else ()
    if length == 1:
        return ((total,),) if total >= 1 else ()
    return tuple((first,) + rest
                 for first in range(1, total - length + 2)
                 for rest in splits(total - first, length - 1))


# Ordinary plane trees: a tuple of children; () is a single vertex.
LEAF = ()
STICK = (LEAF,)


@cache
def plane(n):
    if n == 1:
        return (LEAF,)
    out = [STICK] if n == 2 else []
    for k in range(2, n):
        for sizes in splits(n - 1, k):
            out.extend(product(*(plane(s) for s in sizes)))
    return tuple(out)


@cache
def psize(t):
    return 1 + sum(map(psize, t))


def admissible(t):
    return (len(t) != 1 or t[0] == LEAF) and all(map(admissible, t))


# Disjoint union tags U, UD, DD; U stores only S, its lone r is implicit.
def psi(t):
    if t == STICK:
        return ('U', LEAF)
    if t == (LEAF, LEAF):
        return ('U', STICK)
    first, *rest = t
    if first == LEAF:
        if len(t) >= 3:
            return ('U', tuple(rest))
        return ('DD', STICK, rest[0])
    if len(t) == 2:
        return ('UD', rest[0], first)
    return ('DD', tuple(rest), first)


def unpsi(y):
    tag = y[0]
    if tag == 'U':
        s = y[1]
        if s == LEAF:
            return STICK
        if s == STICK:
            return (LEAF, LEAF)
        return (LEAF,) + s
    if tag == 'UD':
        return (y[2], y[1])
    if y[1] == STICK:
        return (LEAF, y[2])
    return (y[2],) + y[1]


def psi_target(n):
    out = {('U', s) for s in plane(n - 1)} if n >= 2 else set()
    for i in range(2, n - 1):
        out.update(('UD', s, t) for s in plane(i - 1) for t in plane(n - i))
        out.update(('DD', s, t) for s in plane(i) for t in plane(n - i))
    return out


# C structures: A = atom, P = atom followed by C, B = ordered pair.
ATOM = ('A',)


@cache
def schroeder(k):
    if k < 1:
        return ()
    if k == 1:
        return (ATOM,)
    out = [('P', c) for c in schroeder(k - 1)]
    for i in range(1, k):
        out.extend(('B', a, b) for a in schroeder(i) for b in schroeder(k - i))
    return tuple(out)


@cache
def records(n):
    out = [('U', s) for s in plane(n - 1)] if n >= 2 else []
    for i in range(2, n - 1):
        out.extend(('UD', s, b) for s in plane(i - 1) for b in records(n - i))
        out.extend(('DD', a, b) for a in records(i) for b in records(n - i))
    return tuple(out)


def record(t):
    y = psi(t)
    if y[0] == 'U':
        return y
    if y[0] == 'UD':
        return ('UD', y[1], record(y[2]))
    return ('DD', record(y[1]), record(y[2]))


def unrecord(r):
    if r[0] == 'U':
        return unpsi(r)
    if r[0] == 'UD':
        return unpsi(('UD', r[1], unrecord(r[2])))
    return unpsi(('DD', unrecord(r[1]), unrecord(r[2])))


def skeleton(r):
    if r[0] == 'U':
        return ATOM, (r[1],)
    if r[0] == 'UD':
        b, leaves = skeleton(r[2])
        return ('P', b), (r[1],) + leaves
    a, left = skeleton(r[1])
    b, right = skeleton(r[2])
    return ('B', a, b), left + right


def decorate(c, leaves):
    if c == ATOM:
        return ('U', next(leaves))
    if c[0] == 'P':
        return ('UD', next(leaves), decorate(c[1], leaves))
    return ('DD', decorate(c[1], leaves), decorate(c[2], leaves))


# phi-tree: () is bare atom; (node_type, tuple(child_trees)) is a node.
# Each child has one implicit head atom. Node types are retained, not weights.
BARE = ()
SINGLE = ('L', BARE)


class Family:
    def __init__(self, name, types, coeff):
        self.name, self.types, self.coeff = name, types, coeff

    @cache
    def trees(self, n):
        out = [BARE] if n == 1 else []
        for k in range(1, n // 2 + 1):
            for typ in self.types(k):
                for sizes in splits(n - k, k):
                    out.extend((typ, children) for children in
                               product(*(self.trees(s) for s in sizes)))
        return tuple(out)

    @cache
    def objects(self, n):
        out = [('L', g) for g in self.trees(n)]
        for k in range(1, n // 2 + 1):
            for typ in self.types(k):
                for sizes in splits(n, 2 * k):
                    pools = [self.trees(s) if i % 2 == 0 else self.objects(s)
                             for i, s in enumerate(sizes)]
                    for values in product(*pools):
                        out.append(('O', typ, tuple(zip(values[::2], values[1::2]))))
        return tuple(out)

    def valid_tree(self, t):
        return t == BARE or (t[0] in self.types(len(t[1])) and
                                  all(self.valid_tree(g) for g in t[1]))

    def valid_object(self, a):
        if a[0] == 'L':
            return self.valid_tree(a[1])
        return (a[0] == 'O' and a[1] in self.types(len(a[2])) and
                all(self.valid_tree(g) and self.valid_object(b) for g, b in a[2]))


@cache
def tstats(t):
    if t == BARE:
        return 1, 0, 0
    children = [tstats(g) for g in t[1]]
    k = len(children)
    return (k + sum(s[0] for s in children), 1 + sum(s[1] for s in children),
            2 * k - 1 + sum(s[2] for s in children))


def ostats(a):
    if a[0] == 'L':
        n, nodes, defect = tstats(a[1])
        return n, nodes, 0, defect
    n, inner, outer, defect = 0, 0, 1, 2 * len(a[2]) - 1
    for g, b in a[2]:
        gn, gi, gd = tstats(g)
        bn, bi, bo, bd = ostats(b)
        n, inner, outer, defect = n + gn + bn, inner + gi + bi, outer + bo, defect + gd + bd
    return n, inner, outer, defect


def involution(a):
    if a == SINGLE:
        return a
    if a[0] == 'L':
        typ, children = a[1]
        return ('O', typ, tuple((g, SINGLE) for g in children))
    if all(b == SINGLE for g, b in a[2]):
        return ('L', (a[1], tuple(g for g, b in a[2])))
    pairs = list(a[2])
    j = next(i for i, (g, b) in enumerate(pairs) if b != SINGLE)
    g, b = pairs[j]
    pairs[j] = (g, involution(b))
    return ('O', a[1], tuple(pairs))


def bead(parts):
    if parts == (1,):
        return parts
    if parts[-1] == 1:
        return parts[:-2] + (parts[-2] + 1,)
    return parts[:-1] + (parts[-1] - 1, 1)


def blocks(a):
    if a[0] == 'L':
        return (tstats(a[1])[0],)
    return (tstats(a[2][0][0])[0],) + blocks(a[2][0][1])


def to_phi(t):
    if t == LEAF:
        return BARE
    c, leaves = skeleton(record(t))
    return c, tuple(to_phi(s) for s in leaves)


def from_phi(t):
    if t == BARE:
        return LEAF
    return unrecord(decorate(t[0], iter(from_phi(g) for g in t[1])))


def coefficient_checks(d):
    # C=t+tC+C^2, generated separately from enumerated C objects.
    c = [0] * (d + 1)
    for n in range(1, d + 1):
        c[n] = (n == 1) + c[n - 1] + sum(c[i] * c[n - i] for i in range(1, n))
    check(c[1:6] == [1, 2, 6, 22, 90], 'Schroeder printed prefix')
    q = [1 - 2 * c[0]] + [-2 * v - (i == 1) for i, v in enumerate(c[1:], 1)]
    check(mul(q, q, d) == [1, -6, 1] + [0] * (d - 2), 'Schroeder radical')
    r = c[1:]
    rr = mul(r, r, d - 1)
    check(r == [1] + [r[i - 1] + rr[i - 1] for i in range(1, d)], 'C=tR, R=1+tR+tR^2')
    stanley = [0, 1] + [0] * (d - 1)
    for _ in range(d):
        power = mul(stanley, stanley, d)
        forest = power[:]
        for k in range(3, d + 1):
            power = mul(power, stanley, d)
            forest = [u + v for u, v in zip(forest, power)]
        stanley = [0, 1, 1] + forest[2:d]
    check(stanley == solve_phi(c, d), 'Stanley root equation versus F=x+C(xF)')
    check(stanley[1:9] == [1, 1, 1, 3, 7, 19, 53, 153], 'Stanley printed prefix')
    delta = [v - (i == 1) for i, v in enumerate(stanley)]
    u = [0] + stanley[:d]
    ud, dd = mul(u, delta, d), mul(delta, delta, d)
    check(delta == [a + b + e for a, b, e in zip(u, ud, dd)], 'D=U+UD+D^2')
    check(delta == compose(c, u, d), 'D=C(U)')
    # Converse/uniqueness: recover phi by eliminating the lowest even degree;
    # any leftover odd coefficient is a detected obstruction.
    def recover(f):
        u = [0] + f[:d]
        residual = [v - (i == 1) for i, v in enumerate(f)]
        recovered = [0] * (d + 1)
        power = [1] + [0] * d
        for k in range(1, d // 2 + 1):
            power = mul(power, u, d)
            recovered[k] = residual[2 * k]
            residual = [v - recovered[k] * w for v, w in zip(residual, power)]
        check(not any(residual), 'converse recovery obstruction')
        return recovered
    for coeff in ([0] * (d + 1), c, [0, -2, 3, -1] + [0] * (d - 3),
                  [0, 0, -1, 2] + [0] * (d - 3)):
        f = solve_phi(coeff, d)
        g = [(-1) ** (i + 1) * v for i, v in enumerate(f)]
        check(g == solve_phi(coeff, d, -1), 'G=x-phi(xG)')
        identity = [0, 1] + [0] * (d - 1)
        check(compose(f, g, d) == identity, 'series F(G)=x')
        check(compose(g, f, d) == identity, 'series G(F)=x')
        check(recover(f)[:d // 2 + 1] == coeff[:d // 2 + 1], 'converse unique phi')
    # Independent mirror series from H^{-1}(-H), using integer H=x+a*x^2+b*x^3.
    for a, b in product(range(-2, 3), repeat=2):
        h = [0, 1, a, b] + [0] * (d - 3)
        inv = [0] * (d + 1)
        for n in range(1, d + 1):
            inv[n] = (n == 1) - compose(h, inv, n)[n]
        sigma = compose(inv, [-v for v in h], d)
        check(compose(sigma, sigma, d) == [0, 1] + [0] * (d - 1), 'conjugate involution')
        f = [-v for v in sigma]
        u = [0] + f[:d]
        difference = [v - (i == 1) for i, v in enumerate(f)]
        check(compose(u, sigma, d) == u, 'sigma preserves xF')
        check(compose(difference, sigma, d) == difference, 'sigma preserves F-x')
        # Clear the dyadic denominators of sqrt(F/x); all arithmetic stays
        # integral. The denominator of its degree-j coefficient divides 2^(2j).
        scale = 1 << (2 * d)
        root = [scale] + [0] * (d - 1)
        for j in range(1, d):
            numerator = scale * scale * f[j + 1] - sum(root[i] * root[j - i] for i in range(1, j))
            root[j], remainder = divmod(numerator, 2 * scale)
            check(remainder == 0, 'scaled formal square root is integral')
        scaled_h = [0] + root
        check(mul(scaled_h, scaled_h, d) == [scale * scale * v for v in u], 'h^2=xF')
        check(compose(scaled_h, sigma, d) == [-v for v in scaled_h], 'h(sigma)=-h')
        recover(f)
    return c, stanley


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-n', type=int, default=11)
    parser.add_argument('--series-degree', type=int, default=24)
    args = parser.parse_args()
    check(args.max_n >= 1 and args.series_degree >= max(8, args.max_n), 'invalid size/degree')
    started = perf_counter()
    d = args.series_degree
    c, stanley = coefficient_checks(d)
    families = []
    for name, weights in [('zero', {}), ('t', {1: 1}), ('2t', {1: 2}),
                          ('t+t2', {1: 1, 2: 1}), ('t2', {2: 1}),
                          ('t3', {3: 1}), ('2t+2t2', {1: 2, 2: 2})]:
        coeff = [weights.get(k, 0) for k in range(d + 1)]
        families.append(Family(name, lambda k, w=weights: tuple(range(w.get(k, 0))), coeff))
    families.append(Family('Schroeder', schroeder, c))
    expected = {}
    for fam in families:
        check(fam.trees(0) == fam.objects(0) == (), fam.name + ' size-zero class')
        f = solve_phi(fam.coeff, d)
        g = solve_phi(fam.coeff, d, -1)
        identity = [0, 1] + [0] * (d - 1)
        check(compose(f, g, d) == compose(g, f, d) == identity, fam.name + ' inverse series')
        expected[fam.name] = (f, g, compose(f, f, d))
    check(expected['t'][0][1:] == [1] * d, 'F=x/(1-x)')
    check(expected['2t'][0][1:] == [2 ** i for i in range(d)], 'F=x/(1-2x)')
    check(expected['t+t2'][0][1:9] == [1, 1, 1, 2, 4, 7, 13, 26], 't+t2 printed prefix')
    check(plane(0) == schroeder(0) == (), 'size-zero plane/Schroeder classes')
    print(f'Exact series checks: degree={d}; 8 nonnegative phi, 2 signed phi, 25 conjugate involutions', flush=True)
    for n in range(1, args.max_n + 1):
        check(len(plane(n)) == len(set(plane(n))) == stanley[n], f'n={n}: admissible counts')
        check(all(admissible(t) and psize(t) == n for t in plane(n)), f'n={n}: admissible generation')
        if n >= 2:
            target = psi_target(n)
            images = {psi(t) for t in plane(n)}
            check(images == target and len(images) == len(plane(n)), f'n={n}: Psi target/injectivity')
            for t in plane(n):
                check(unpsi(psi(t)) == t, f'n={n}: Psi inverse')
            for y in target:
                t = unpsi(y)
                check(admissible(t) and psize(t) == n and psi(t) == y, f'n={n}: Psi reverse inverse/size')
            recs = set(records(n))
            check({record(t) for t in plane(n)} == recs and len(recs) == len(plane(n)), f'n={n}: record bijection')
            for r in recs:
                t = unrecord(r)
                check(admissible(t) and psize(t) == n and record(t) == r, f'n={n}: record reverse inverse')
                typ, leaves = skeleton(r)
                check(typ in schroeder(len(leaves)) and decorate(typ, iter(leaves)) == r,
                      f'n={n}: Schroeder skeleton/decorate')
        check(len(schroeder(n)) == len(set(schroeder(n))) == c[n], f'n={n}: Schroeder count')
        summaries = []
        for fam in families:
            prefix = f'n={n} phi={fam.name}: '
            trees, objects = fam.trees(n), fam.objects(n)
            tree_set, object_set = set(trees), set(objects)
            f, g, fg = expected[fam.name]
            check(len(trees) == len(tree_set) == f[n], prefix + 'tree count')
            check(len(objects) == len(object_set) == fg[n], prefix + 'composition count')
            signed_tree = 0
            for t in trees:
                size, nodes, defect = tstats(t)
                check(fam.valid_tree(t) and size == n and defect == n - 1, prefix + 'tree size/finiteness')
                signed_tree += (-1) ** nodes
            check(signed_tree == g[n], prefix + 'negative-node G count')
            inner_sum = outer_sum = fixed = 0
            for obj in objects:
                size, inner, outer, defect = ostats(obj)
                check(size == n and defect == n - 1, prefix + 'composition size/finiteness')
                image = involution(obj)
                # Membership in the independently generated size-n target is
                # stronger than a second recursive structural-validity test.
                check(image in object_set, prefix + 'I lands in target')
                check(involution(image) == obj, prefix + 'I squared')
                size2, inner2, outer2, _ = ostats(image)
                check(size2 == n and inner2 + outer2 == inner + outer, prefix + 'I size/node preservation')
                check((image == SINGLE) == (obj == SINGLE), prefix + 'I nonatom lemma')
                if obj != SINGLE:
                    check((inner2 - inner) % 2 == 1, prefix + 'I inner sign reversal')
                    check((outer2 - outer) % 2 == 1, prefix + 'I outer sign reversal')
                check((image == obj) == (obj == SINGLE), prefix + 'I fixed points')
                fixed += image == obj
                inner_sum += (-1) ** inner
                outer_sum += (-1) ** outer
                if fam.name == 't':
                    parts = blocks(obj)
                    check(bead(parts) == blocks(image) and bead(bead(parts)) == parts,
                          prefix + 'bead correspondence/involution')
                    check((-1) ** (n - len(parts)) == (-1) ** inner, prefix + 'bead sign')
            check(inner_sum == outer_sum == fixed == (n == 1), prefix + 'signed cancellation')
            if fam.name == 't':
                comps = {p for k in range(1, n + 1) for p in splits(n, k)}
                check({blocks(a) for a in objects} == comps and len(comps) == 2 ** (n - 1), prefix + 'bead bijection/count')
            if fam.name == 'Schroeder':
                check({to_phi(t) for t in plane(n)} == tree_set, prefix + 'Stanley/phi bijection')
                for t in plane(n):
                    check(from_phi(to_phi(t)) == t, prefix + 'Stanley/phi forward inverse')
                for t in trees:
                    s = from_phi(t)
                    check(admissible(s) and psize(s) == n and to_phi(s) == t, prefix + 'Stanley/phi reverse inverse')
            summaries.append(f'{fam.name}={len(trees)}/{len(objects)}')
        print(f'n={n}: A={len(plane(n))} C={len(schroeder(n))}; trees/composites ' + ', '.join(summaries), flush=True)
    print(f'Runtime: {perf_counter() - started:.3f}s; exhaustive n=1..{args.max_n}; series degree={d}', flush=True)
    print('ALL CHECKS PASS')


if __name__ == '__main__':
    try:
        main()
    except AssertionError as exc:
        # Only a failed check is reported as FAIL; any other exception propagates with its traceback, so the
        # mutation suite (fail_pattern) cannot count a crash as a rejection.
        sys.exit(f'FAIL: assertion: {exc}')
