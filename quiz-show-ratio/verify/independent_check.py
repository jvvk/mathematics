"""Independent exact recheck, written by Codex (OpenAI) during its proof check; shares no code with certificate.py.

Needs sympy (exact rational simplex for the matrix games). Run: python3 independent_check.py
"""
import sys
if not __debug__:
    sys.exit("run without -O: the checks below are assert statements")
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations
from math import prod
from random import Random
from sympy.solvers.simplex import linprog


def clip(poly, a, b, d):
    out = []
    for p, q in zip(poly, poly[1:] + poly[:1]):
        hp, hq = a*p[0] + b*p[1] - d, a*q[0] + b*q[1] - d
        if hp <= 0:
            out.append(p)
        if (hp < 0 < hq) or (hq < 0 < hp):
            t = hp / (hp-hq)
            out.append(tuple(p[i] + t*(q[i]-p[i]) for i in range(2)))
    return list(dict.fromkeys(out))


def polygon(alpha, total_only=False):
    n = len(alpha)
    c = [(1-a)/a for a in alpha]
    # Singleton constraints bound F. For G use a larger valid rectangle.
    f = 1-prod(alpha)
    sx, uy = (f/sum(c), f/F(n)) if total_only else (min(alpha), 1-max(alpha))
    poly = [(F(0), F(0)), (sx, F(0)), (sx, uy), (F(0), uy)]
    inequalities = {}
    masks = [2**n-1] if total_only else range(1, 2**n)
    for mask in masks:
        S = [i for i in range(n) if mask >> i & 1]
        g = 1-prod(alpha[i] for i in S)
        for bits in range(2**len(S)):
            a = sum((c[i] for j, i in enumerate(S) if bits >> j & 1), F(0))
            b = len(S)-bits.bit_count()
            inequalities[a, b] = min(g, inequalities.get((a, b), g))
    for (a, b), d in inequalities.items():
        poly = clip(poly, a, b, d)
    assert poly
    return poly


def optimum(poly, m):
    value = max(m*s+u for s, u in poly)
    return value, [p for p in poly if m*p[0]+p[1] == value]


def parameters(alpha, m):
    c = [(1-a)/a for a in alpha]
    n = len(c)
    k = next(i for i in range(n) if i == n-1 or m <= sum(c[:i+1])/F(n-i-1))
    vk = (1-prod(alpha))*(m+c[k])/(sum(c[:k+1])+(n-k-1)*c[k])
    return k, c, vk


counts = dict(families=0, intervals=0, points=0, optimal_vertices=0, matrix_games=0)


def check_family(alpha):
    p, q = polygon(alpha), polygon(alpha, True)
    cuts = {F(0)}
    # Every possible crossing of supporting affine functions, not just the
    # actual support changes. Thus all positive M are covered exactly.
    for poly in (p, q):
        for (s, u), (t, v) in combinations(poly, 2):
            if s != t and (m := (v-u)/(s-t)) > 0:
                cuts.add(m)
    c = [(1-a)/a for a in alpha]
    cuts.update(sum(c[:j])/F(len(c)-j) for j in range(1, len(c)))
    cuts = sorted(cuts)
    mids = [(a+b)/2 for a, b in zip(cuts, cuts[1:])] + [cuts[-1]+1]
    for m in cuts + mids:
        v, vp = optimum(p, m)
        w, wq = optimum(q, m)
        k, c, vk = parameters(alpha, m)
        assert w == vk, (alpha, m, 'w != vk')
        assert 0 < v <= w
        if m > 0:
            for s, u in vp:
                assert u <= c[k]*s, (alpha, m, 'lemma', s, u, k)
                counts['optimal_vertices'] += 1
        if m in mids:
            s, u = vp[0]
            t, z = wq[0]
            assert s*z-u*t >= 0, (alpha, m, 'negative ratio derivative')
    ratios = [optimum(p, m)[0]/optimum(q, m)[0] for m in cuts]
    assert all(a <= b for a, b in zip(ratios, ratios[1:]))
    # Corollary threshold, including equality, checked independently.
    assert optimum(p, sum(c[:-1]))[0] == optimum(q, sum(c[:-1]))[0]
    counts['families'] += 1
    counts['intervals'] += len(mids)
    counts['points'] += len(cuts)
    return p


def matrix_check(alpha, m, expected):
    n = len(alpha)
    # Direct success-prize and failure-prize probabilities, without B(g).
    A = []
    for order in permutations(range(n)):
        reach = F(1)
        success, failure = [F(0)]*n, [F(0)]*n
        for i in order:
            success[i], failure[i] = reach*alpha[i], reach*(1-alpha[i])
            reach *= alpha[i]
        A.append([m*success[i]+failure[j] for i in range(n) for j in range(n)])
    nr, nc = len(A), n*n
    low, ps = linprog([0]*nr+[-1],
        [[-A[i][j] for i in range(nr)]+[1] for j in range(nc)], [0]*nc,
        [[1]*nr+[0]], [1])
    high, qs = linprog([0]*nc+[1], [row+[-1] for row in A], [0]*nr,
        [[1]*nc+[0]], [1])
    # Check both certificates exactly; do not just trust the solver's value.
    assert all(x >= 0 for x in ps+qs)
    assert sum(ps[:-1]) == sum(qs[:-1]) == 1
    assert all(sum(ps[i]*A[i][j] for i in range(nr)) >= -low for j in range(nc))
    assert all(sum(qs[j]*A[i][j] for j in range(nc)) <= high for i in range(nr))
    assert -low == high == expected, (alpha, m, -low, high, expected)
    counts['matrix_games'] += 1


def main():
    grid = [F(1,10), F(1,3), F(2,3), F(9,10)]
    families = {a for n in range(1,7) for a in combinations_with_replacement(grid,n)}
    grid2 = [F(j,6) for j in range(1,6)]
    families.update(a for n in range(1,5) for a in combinations_with_replacement(grid2,n))
    rng = Random(20261129)
    extreme = [F(1,10**9), F(1,10**6), F(1,100), F(1,2), F(99,100),
               1-F(1,10**6), 1-F(1,10**9)]
    for n in range(1,9):
        families.add((F(1,2),)*n)
        families.add((extreme[0],)*n)
        families.add((extreme[-1],)*n)
        for _ in range(12):
            families.add(tuple(sorted(rng.choices(extreme,k=n))))
    tables = [((F(1,5),F(2,5),F(9,10)),
               ['0.001','0.1','1','1.9','2.1','5.4','5.6','10','100']),
              ((F(1,5),F(4,5),F(9,10)),
               ['0.1','1','1.9','2.1','4.2','4.3','10'])]
    families.update(a for a, _ in tables)
    for alpha in sorted(families,key=lambda a:(len(a),a)):
        p = check_family(alpha)
        if len(alpha) <= 3 and all(a in grid for a in alpha):
            c = [(1-a)/a for a in alpha]
            ms = {F(1,1000),F(1),F(1000)}
            ms.update(sum(c[:j])/F(len(c)-j) for j in range(1,len(c)))
            for m in sorted(ms):
                matrix_check(alpha,m,optimum(p,m)[0])
    for alpha in [(F(1,10),F(1,3),F(2,3),F(9,10)), (F(1,2),)*4]:
        for m in [F(1,1000),F(1),F(1000)]:
            matrix_check(alpha,m,optimum(polygon(alpha),m)[0])
    print('EXACT POLYGON/MATRIX CHECKS:', counts, flush=True)
    print('Violations: ratio=0, lemma=0, w_vs_vk=0, matrix_vs_polygon=0', flush=True)
    print('TABLE RECOMPUTATION: alpha; M; k; lambda; vk; v; ratio_percent', flush=True)
    for alpha, ms in tables:
        p = polygon(alpha)
        for text in ms:
            m = F(text)
            k, c, vk = parameters(alpha,m)
            v = optimum(p,m)[0]
            matrix_check(alpha,m,v)
            print(','.join(map(str,alpha)), text, k+1,
                  f'{float(vk/(1-prod(alpha))):.4f}', f'{float(vk):.4f}',
                  f'{float(v):.4f}', f'{float(100*v/vk):.2f}', flush=True)
    print('Final exact matrix games:',counts['matrix_games'],flush=True)
    for alpha, _ in tables:
        p = polygon(alpha)
        print('Exact vertices',','.join(map(str,alpha)),p,flush=True)
    alpha = tables[0][0]
    m = F(11,2)
    print('First family M=11/2: v =',optimum(polygon(alpha),m)[0],
          '; vk =',parameters(alpha,m)[2],flush=True)
    print('First family M=1/1000: exact ratio =',
          optimum(polygon(alpha),F(1,1000))[0]/parameters(alpha,F(1,1000))[2],flush=True)
    print('First family M=10: exact lambda =',
          parameters(alpha,F(10))[2]/(1-prod(alpha)),flush=True)
    print('PASS',flush=True)


if __name__ == '__main__':
    main()
