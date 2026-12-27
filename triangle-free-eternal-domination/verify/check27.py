"""The graph on 27 vertices: 7 disjoint edges and 13 words of the binary Hamming code of length 7. Needs numpy.

python3 -I check27.py edges    prints the edge list for closure27.cpp
python3 -I check27.py          checks that there is no triangle, alpha = 13 and theta = 14, and finds the greatest
                               family of 13-sets closed under every attack (about 90 seconds, 2 GB); no code shared with closure27.cpp"""

import sys
from functools import lru_cache

WORDS = ('1100001 1010010 0110011 0110100 1010101 1100110 0000111 1111000 0011001 0101010 1001011 1001100 0101101').split()
N, K = 27, 13
EDGES = [(2 * i, 2 * i + 1) for i in range(7)] + [(2 * i + int(w[i]), 14 + j) for j, w in enumerate(WORDS) for i in range(7)]
if sys.argv[1:] == ['edges']:
    print(*(f'{u} {v}' for u, v in EDGES))
    sys.exit()

import numpy as np

nb = [0] * N
for u, v in EDGES:
    nb[u] |= 1 << v
    nb[v] |= 1 << u
FULL = (1 << N) - 1

def alpha(free):
    if not free:
        return 0
    v = max((i for i in range(N) if free >> i & 1), key=lambda i: (nb[i] & free).bit_count())
    if not nb[v] & free:
        return free.bit_count()
    return max(1 + alpha(free & ~nb[v] & ~(1 << v)), alpha(free & ~(1 << v)))

@lru_cache(None)
def matching(free):
    if not free:
        return 0
    v = free.bit_length() - 1
    rest = free ^ (1 << v)
    best = matching(rest)
    for w in range(v):
        if best == free.bit_count() // 2:
            break
        if nb[v] & rest & (1 << w):
            best = max(best, 1 + matching(rest ^ (1 << w)))
    return best

def closed_family():
    every = np.arange(1 << N, dtype=np.uint32)
    member = np.bitwise_count(every) == K
    sets = every[member]
    del every
    print('sets of 13 vertices:', len(sets), flush=True)
    while True:
        good = np.ones(len(sets), bool)
        for v in range(N):
            answered = (sets >> np.uint32(v) & 1).astype(bool)
            for u in range(N):
                if nb[v] >> u & 1:
                    can = np.flatnonzero(~answered & (sets >> np.uint32(u) & 1).astype(bool))
                    answered[can] = member[(sets[can] ^ np.uint32(1 << u)) | np.uint32(1 << v)]
            good &= answered
        if good.all():
            return sets, member
        member[sets[~good]] = False
        sets = sets[good]

try:
    assert len(set(EDGES)) == 98 and len(set(WORDS)) == 13, 'edges'
    assert not any(nb[u] & nb[v] for u, v in EDGES), 'triangle'
    assert alpha(FULL) == 13, 'alpha'
    assert N - matching(FULL) == 14, 'theta'
    print('98 edges, no triangle, alpha = 13, theta = 14', flush=True)
    sets, member = closed_family()
    assert len(sets), 'no closed family'
    assert member[sum(1 << v for v in range(14, 27))], 'the position with all guards on words'
    print('greatest closed family:', len(sets))
except AssertionError as e:
    print('FAILED: check27.py:', e)
    sys.exit(1)
