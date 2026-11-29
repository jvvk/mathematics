#!/usr/bin/env python3
"""Independent exhaustive checker for prism.tex; Python 3.11+, stdlib only.

No paper formula generates an object. Orientations use labelled multigraph edges.
Colourings enumerate restricted-growth colourings of vertices (one representative
per permutation of colour names); falling factorials restore all named colours.
The latter is exhaustive symmetry reduction, not a transfer-matrix calculation.
Default n<=7; --max-n changes the bound. n=1 is used only for compressed type words.
"""
import argparse
from collections import Counter
from itertools import product
from math import comb
import sys
from time import perf_counter

if not __debug__:
    sys.exit('FAIL: assertions are required; do not run under python -O')

def check(ok, message):
    assert ok, message

def chromatic(n, q):
    return (q*q-3*q+3)**n+(q-1)*(3-q)**n+(q-1)*(1-q)**n+q*q-3*q+1

def acyclic_formula(n):
    return 7**n-2*4**n-2**(n+1)+5

def edges(n):
    # Distinct edge positions remain distinct when n=2.
    return ([(n+i, i) for i in range(n)] +
            [(i, (i+1)%n) for i in range(n)] +
            [(n+i, n+(i+1)%n) for i in range(n)])

def is_acyclic(n, bits, es):
    adj = [0]*(2*n)
    indeg = [0]*(2*n)
    for j, (a,b) in enumerate(es):
        if not (bits >> j & 1):
            a,b = b,a
        # Multiplicity is irrelevant to reachability, but antiparallel arcs aren't.
        adj[a] |= 1 << b
    for row in adj:
        while row:
            bit = row & -row
            indeg[bit.bit_length()-1] += 1
            row -= bit
    todo = [i for i,d in enumerate(indeg) if not d]
    count = 0
    while todo:
        a = todo.pop()
        count += 1
        row = adj[a]
        while row:
            bit = row & -row
            b = bit.bit_length()-1
            indeg[b] -= 1
            if not indeg[b]:
                todo.append(b)
            row -= bit
    return count == 2*n

def square_free(r, t, b):
    n = len(r)
    return not any((r[i],t[i],b[i],r[(i+1)%n]) in
                   ((1,1,0,0),(0,0,1,1)) for i in range(n))

def winding(r, t, b, direction):
    if direction == 0:
        return winding(tuple(1-x for x in r), tuple(1-x for x in t),
                       tuple(1-x for x in b), 1)
    # Follow every possible row choice through the actual oriented edges.
    n = len(r)
    for initial in (0,1):
        rows = {initial}
        for i in range(n):
            rows = {row for row in rows if (t if row == 0 else b)[i] == direction}
            nxt = (i+1)%n
            expanded = set(rows)
            for row in rows:
                if (row == 0 and r[nxt] == 0) or (row == 1 and r[nxt] == 1):
                    expanded.add(1-row)
            rows = expanded
            if not rows:
                break
        if initial in rows:
            return True
    return False

def to_ring(r,t,b):
    labels = tuple('N' if t[i] == b[i] else 'H' if t[i] else 'L'
                   for i in range(len(r)))
    return tuple(r), labels

def from_ring(r, labels):
    return tuple(r), tuple(int(x != 'L') for x in labels), tuple(int(x != 'H') for x in labels)

def ring_info(r, labels):
    n = len(r)
    adj = [0]*n
    for i in range(n):
        a,b = (i-1)%n,i
        if not r[i]:
            a,b = b,a
        adj[a] |= 1 << b
    incoming = [0]*n
    for a,row in enumerate(adj):
        for b in range(n):
            if row >> b & 1:
                incoming[b] |= 1 << a
    valid = all(not (x == 'H' and not adj[i]) and
                not (x == 'L' and not incoming[i]) for i,x in enumerate(labels))
    reach = list(adj)
    for i in range(n):
        reach[i] |= 1 << i
    for k in range(n):
        for i in range(n):
            if reach[i] >> k & 1:
                reach[i] |= reach[k]
    hs = sum(1 << i for i,x in enumerate(labels) if x == 'H')
    ls = sum(1 << i for i,x in enumerate(labels) if x == 'L')
    red = 0
    for i in range(n):
        if hs >> i & 1:
            red |= reach[i]
    blue = sum(1 << i for i in range(n) if reach[i] & ls)
    no_path = not red & ls
    colours = tuple('R' if red >> i & 1 else 'B' if blue >> i & 1 else 'G' for i in range(n))
    return valid, no_path, colours

def arcs(colours):
    n = len(colours)
    starts = [i for i in range(n) if colours[i] != colours[i-1]]
    if not starts:
        return [(colours[0], n)]
    return [(colours[i], (starts[(j+1)%len(starts)]-i)%n) for j,i in enumerate(starts)]

def profile_formula(colours):
    aa = arcs(colours)
    if len(aa) == 1:
        return 3**len(colours)-1 if aa[0][0] != 'G' else 0
    out = 1
    for c,m in aa:
        if c == 'G':
            out *= 2**(m-1)
        elif m == 1:
            return 0
        else:
            out *= 2*3**(m-2)
    return out

def word_profile(word):
    n = len(word)
    cuts = [i for i in range(n) if word[i-1] in 'uv' and word[i] in 'vwz']
    if not cuts:
        return None
    colours = ['?']*n
    for j,start in enumerate(cuts):
        length = (cuts[(j+1)%len(cuts)]-start)%n or n
        block = ''.join(word[(start+k)%n] for k in range(length))
        if block[0] == 'v':
            c = 'G'
        elif 'v' in block:
            c = 'B'
        else:
            c = 'R'
        for k in range(length):
            colours[(start+k)%n] = c
    return tuple(colours)

def check_orientations(n):
    es = edges(n)
    counts = Counter()
    sf_by_changes = Counter()
    sf_by_rungs = Counter()
    for first in (0,1):
        local = sum(square_free((first,last),(top,1),(bottom,1))
                    for last,top,bottom in product((0,1),repeat=3))
        check(local == 7, f'n={n} local orientation count')
    images = set()
    for bits in range(1 << (3*n)):
        r = tuple(bits >> i & 1 for i in range(n))
        t = tuple(bits >> (n+i) & 1 for i in range(n))
        b = tuple(bits >> (2*n+i) & 1 for i in range(n))
        sf = square_free(r,t,b)
        ac = is_acyclic(n,bits,es)
        counts['acyclic'] += ac
        if not sf:
            check(not ac, f'n={n} directed square acyclic: {bits}')
            continue
        counts['sf'] += 1
        k = sum(r[i] != r[i-1] for i in range(n))
        sf_by_changes[k] += 1
        sf_by_rungs[r] += 1
        fw, bw = winding(r,t,b,1), winding(r,t,b,0)
        check(ac == (not fw and not bw), f'n={n} cycle lemma: {bits}')
        counts['forward'] += fw
        counts['backward'] += bw
        counts['both'] += fw and bw
        counts['nonneutral'] += fw and any(t[i] != b[i] for i in range(n))
        counts['allFF'] += fw and all(t[i] == b[i] == 1 for i in range(n))
        if all(t[i] or b[i] for i in range(n)):
            ring = to_ring(r,t,b)
            valid, no_path, _ = ring_info(*ring)
            check(valid, f'n={n} map target: {ring}')
            check(from_ring(*ring) == (r,t,b), f'n={n} map inverse: {ring}')
            check(ring not in images, f'n={n} map injectivity')
            images.add(ring)
            check(fw == no_path, f'n={n} ring reachability lemma: {ring}')
    expected = {'acyclic':acyclic_formula(n), 'sf':7**n+1,
                'forward':4**n+2**n, 'backward':4**n+2**n,
                'both':4, 'nonneutral':4**n, 'allFF':2**n}
    check(counts == Counter(expected), f'n={n} orientation counts: {dict(counts)} != {expected}')
    for k in range(n+1):
        want = 2*comb(n,k)*3**k*4**(n-k) if k%2 == 0 else 0
        check(sf_by_changes[k] == want, f'n={n} rung-change refinement k={k}')
    for r in product((0,1),repeat=n):
        k = sum(r[i] != r[i-1] for i in range(n))
        check(k%2 == 0 and sf_by_rungs[r] == 3**k*4**(n-k),
              f'n={n} fixed-rung count {r}')
    profiles = Counter()
    target_count = 0
    for r in product((0,1), repeat=n):
        for labels in product('HNL', repeat=n):
            valid, no_path, colours = ring_info(r,labels)
            if not valid:
                continue
            target_count += 1
            check((r,labels) in images, f'n={n} map surjectivity')
            rr,tt,bb = from_ring(r,labels)
            check(square_free(rr,tt,bb) and all(tt[i] or bb[i] for i in range(n)), f'n={n} inverse target')
            check(to_ring(rr,tt,bb) == (r,labels), f'n={n} reverse inverse')
            if no_path and any(x != 'N' for x in labels):
                profiles[colours] += 1
    check(target_count == len(images), f'n={n} target size')
    for colours in product('RBG', repeat=n):
        check(profiles[colours] == profile_formula(colours), f'n={n} arc count {colours}: {profiles[colours]}')
    words = Counter()
    special = Counter()
    for word in product('uv wz'.replace(' ',''), repeat=n):
        pp = word_profile(word)
        if pp is None:
            special['no cut'] += 1
        elif len(set(pp)) == 1:
            special[pp[0]] += 1
        else:
            words[pp] += 1
    multicolour = Counter({p:c for p,c in profiles.items() if len(set(p)) > 1})
    check(words == multicolour, f'n={n} block lemma colour refinement')
    want = {'no cut':2**n+1,'G':2**n-1,'R':3**n-2**n-1,'B':3**n-2**n-1}
    check(special == Counter(want), f'n={n} special words: {special}')
    check(sum(profiles.values()) == 4**n, f'n={n} good-ring count')
    return counts

def named_proper_colourings(n, q):
    order = [v for i in range(n) for v in (i,n+i)]
    rank = {v:i for i,v in enumerate(order)}
    earlier = [[] for _ in order]
    for a,b in edges(n):
        x,y = sorted((rank[a],rank[b]))
        earlier[y].append(x)
    colours = [-1]*(2*n)
    def visit(i):
        if i == 2*n:
            return 1
        total = 0
        for c in range(q):
            if all(colours[j] != c for j in earlier[i]):
                colours[i] = c
                total += visit(i+1)
        return total
    return visit(0)

def colour_partitions(n):
    """Enumerate actual vertex assignments modulo colour names; only rungs filtered.
    Vertices are visited u0,v0,u1,v1,... . No horizontal constraint is
    imposed here: their equality signatures also count every IE intermediate.
    """
    width = 2*n+1
    hist = [[0]*width for _ in range(1 << (2*n))]
    a = [0]*(2*n)
    def visit(pos, used, mask):
        if pos == 2*n:
            endmask = mask
            if a[-2] == a[0]:
                endmask |= 1 << (2*(n-1))
            if a[-1] == a[1]:
                endmask |= 1 << (2*(n-1)+1)
            hist[endmask][used] += 1
            return
        for col in range(used+1):
            if pos%2 and col == a[pos-1]:
                continue
            a[pos] = col
            mm = mask
            if pos >= 2 and a[pos] == a[pos-2]:
                mm |= 1 << (2*(pos//2-1)+pos%2)
            visit(pos+1, max(used,col+1), mm)
    # Fix the first colour, avoiding a redundant zero-colour branch.
    a[0] = 0
    visit(1,1,0)
    direct = hist[0][:]
    # For each required equality mask sum all actual assignments satisfying it.
    for bit in range(2*n):
        for mask in range(1 << (2*n)):
            if not mask >> bit & 1:
                dst,src = hist[mask],hist[mask | (1 << bit)]
                for k in range(width):
                    dst[k] += src[k]
    return direct,hist

def evaluate(coeffs, q):
    falling = 1
    out = coeffs[0]
    for k in range(1,len(coeffs)):
        falling *= q-k+1
        out += coeffs[k]*falling
    return out

def cycle_partitions(n):
    coeffs = [0]*(n+1)
    a = [0]*n
    def visit(i, used):
        if i == n:
            if a[-1] != a[0]:
                coeffs[used] += 1
            return
        for c in range(used+1):
            if c != a[i-1]:
                a[i] = c
                visit(i+1,max(used,c+1))
    visit(1,1)
    return coeffs

def run_formula(m, runs, q):
    if not runs:
        return q*(q-1)**m
    return (q-1)**(m-runs)*((q-1)**runs+(q-1))

def check_colours(n, data, compressed):
    direct,hist = data
    cycles = {r:cycle_partitions(r) for r in range(2,n+1)}
    for q in range(2*n+1):
        for r,coeffs in cycles.items():
            check(evaluate(coeffs,q) == (q-1)**r+(-1)**r*(q-1),
                  f'n={n} q={q} ordinary cycle r={r}')
        values = [evaluate(row,q) for row in hist]
        actual = evaluate(direct,q)
        if q <= 4:
            named = named_proper_colourings(n,q)
            check(named == actual, f'n={n} q={q} named colour enumeration: {named} != {actual}')
        check(actual == chromatic(n,q), f'n={n} q={q} chromatic: {actual} != {chromatic(n,q)}')
        by_free = Counter()
        no_free = 0
        all_ie = 0
        for mask,value in enumerate(values):
            # Inverse encoding: 0 free, 1 bottom, 2 top, 3 stay.
            types = tuple(mask >> (2*i) & 3 for i in range(n))
            free = sum(1 << i for i,x in enumerate(types) if x == 0)
            m = sum(x in (1,2) for x in types)
            signed = (-1)**m*value
            all_ie += signed
            if free:
                by_free[free] += signed
            else:
                no_free += signed
                w = tuple(x for x in types if x != 3)
                if not w:
                    want = q*(q-1)
                else:
                    runs = sum(w[i] != w[i-1] for i in range(m))
                    want = run_formula(m,runs,q)
                    # Contracting stay gaps preserves the actual column count.
                    cmask = sum(x << (2*i) for i,x in enumerate(w))
                    check(value == evaluate(compressed[m][1][cmask],q), f'n={n} q={q} stay contraction {types}')
                check(value == want, f'n={n} q={q} runs lemma {types}: {value} != {want}')
        check(all_ie == actual, f'n={n} q={q} inclusion-exclusion weight')
        for free in range(1,1 << n):
            k = free.bit_count()
            want = (q*(q-1))**k*(3-2*q)**(n-k)
            check(by_free[free] == want, f'n={n} q={q} fixed free set {free}')
        want_free = (q*q-3*q+3)**n-(3-2*q)**n
        check(sum(by_free.values()) == want_free, f'n={n} q={q} free lemma')
        want_no = (3-2*q)**n+(q-1)*(1-q)**n+(q-1)*(3-q)**n+q*q-3*q+1
        check(no_free == want_no, f'n={n} q={q} no-free total')
        # The final remark's local count, by actual pairs of distinct colours.
        if q >= 2:
            local = sum(a != 0 and b != 1 for a in range(q) for b in range(q) if a != b)
            check(local == q*q-3*q+3, f'n={n} q={q} local count')
        for m in range(1,n+1):
            total = 0
            for w in product((1,2),repeat=m):
                mask = sum(x << (2*i) for i,x in enumerate(w))
                total += evaluate(compressed[m][1][mask],q)
            want = 2**m*(q-1)**m+(q-1)*(q**m+(q-2)**m)
            check(total == want, f'n={n} q={q} sum-runs m={m}')
    # 2n+1 distinct evaluations prove identity, since degrees are <=2n.
    check(chromatic(n,-1) == acyclic_formula(n), f'n={n} Stanley specialization')
    return evaluate(direct,2),evaluate(direct,3),evaluate(direct,4),sum(hist[0])

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--max-n', type=int, default=7)
    args = ap.parse_args()
    check(args.max_n >= 2, '--max-n must be at least 2')
    compressed = {1:colour_partitions(1)}
    for n in range(2,args.max_n+1):
        tick = perf_counter()
        counts = check_orientations(n)
        compressed[n] = colour_partitions(n)
        c2,c3,c4,partitions = check_colours(n,compressed[n],compressed)
        print(f'n={n}: orientations={8**n} acyclic={counts["acyclic"]} square-free={counts["sf"]} forward={counts["forward"]} both={counts["both"]} good={4**n} chi(2,3,4)=({c2},{c3},{c4}) q=0..{2*n} colour-orbits={partitions} PASS ({perf_counter()-tick:.3f}s)', flush=True)
    print('ALL CHECKS PASS',flush=True)

if __name__ == '__main__':
    try:
        main()
    except AssertionError as exc:
        sys.exit(f'FAIL: {exc}')
