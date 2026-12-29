"""Generate or independently check the explicit 24-point witness. Python 3.8+."""
import json
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path

path = Path(__file__).with_name('witness24.json')


def construction():
    squares = {i*i % 23 for i in range(1, 23)}
    return sorted({tuple(sorted((b, (b+a) % 23, (b+a*r) % 23)))
                   for a in squares for b in range(23) for r in (2, 3, 5, 13)})


def check(obj):
    if obj['n'] != 24:
        raise ValueError('Expected 24 points')
    vertices = range(24)
    triples = set(map(tuple, obj['triples']))
    if len(triples) != len(obj['triples']) or not triples <= set(combinations(vertices, 3)):
        raise ValueError('Invalid or duplicate triple')
    even = {q for q in combinations(vertices, 4)
            if sum(t in triples for t in combinations(q, 3)) % 2 == 0}
    counts = Counter()
    for w in combinations(vertices, 5):
        k = sum(q in even for q in combinations(w, 4))
        if k not in (1, 3):
            raise ValueError(f'Failed on {w} with {k} even faces')
        counts[k] += 1
    print(len(triples), 'triples,', len(even), 'even four-sets')
    print('Five-sets by number of even four-sets:', dict(sorted(counts.items())))
    print('Even four-sets per triple:', dict(Counter(
        sum(tuple(sorted((*t, x))) in even for x in vertices if x not in t)
        for t in combinations(vertices, 3))))


if __name__ == '__main__':
    if sys.argv[1:] == ['--generate']:
        path.write_text(json.dumps(dict(n=24, triples=construction())) + '\n')
    obj = json.loads(path.read_text())
    check(obj)
    if sorted(map(tuple, obj['triples'])) != construction():
        raise ValueError('The file disagrees with the affine construction')
