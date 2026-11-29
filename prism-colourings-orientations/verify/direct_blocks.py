"""Direct run/block bijection for the multiclass ring identity.

Run with python3 -I checks/direct_blocks.py 8.
The alphabet is u,v,w,z. Cut after {u,v} before {v,w,z}.
Blocks: M = vu*, S = {w,z}+u+, T = {w,z}+vu*.
"""
import os
import sys
from collections import Counter
from itertools import product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ring import ring_graph, valid


if not __debug__:
    raise SystemExit("FAIL: assertions are required; do not run under python -O")

def closure(starts, adjacency):
    seen = set(starts)
    todo = list(seen)
    while todo:
        for j in adjacency[todo.pop()]:
            if j not in seen:
                seen.add(j)
                todo.append(j)
    return seen


def get_classes(orientation, labels):
    outs, ins = ring_graph(orientation)
    S = closure([i for i, x in enumerate(labels) if x == 'A'], outs)
    T = closure([i for i, x in enumerate(labels) if x == 'B'], ins)
    assert not S & T
    return tuple('S' if i in S else 'T' if i in T else 'M'
                 for i in range(len(labels)))


def class_arcs(classes):
    n = len(classes)
    starts = [i for i in range(n) if classes[i - 1] != classes[i]]
    assert starts
    answer = []
    for a in starts:
        arc = [a]
        while classes[(arc[-1] + 1) % n] == classes[a]:
            arc.append((arc[-1] + 1) % n)
        answer.append((classes[a], arc))
    return answer


def encode(orientation, labels, classes):
    word = ['?'] * len(classes)
    for C, arc in class_arcs(classes):
        m = len(arc)
        if C == 'M':
            code = ['v'] + ['u' if orientation[i] else 'v' for i in arc[1:]]
        else:
            assert m >= 2
            code = ['w' if orientation[arc[1]] else 'z']
            for k in range(1, m - 1):
                prev, nex = orientation[arc[k]], orientation[arc[k + 1]]
                if prev != nex:
                    code.append('u')
                else:
                    code.append('w' if labels[arc[k]] == ('A' if C == 'S' else 'B') else 'z')
            code.append('u')
            if C == 'T':
                code = ['v' if x == 'u' and code[j - 1] != 'u' else x
                        for j, x in enumerate(code)]
        for i, x in zip(arc, code):
            word[i] = x
    return ''.join(word)


def block_classes(word):
    n = len(word)
    cuts = [i for i in range(n) if word[i - 1] in 'uv' and word[i] in 'vwz']
    if not cuts:
        return None
    classes = ['?'] * n
    for a in cuts:
        arc = [a]
        while (arc[-1] + 1) % n not in cuts:
            arc.append((arc[-1] + 1) % n)
        block = ''.join(word[i] for i in arc)
        if block[0] == 'v':
            assert set(block[1:]) <= {'u'}
            C = 'M'
        else:
            p = 0
            while p < len(block) and block[p] in 'wz':
                p += 1
            assert 0 < p < len(block)
            C = 'S' if block[p] == 'u' else 'T'
            assert set(block[p + 1:]) <= {'u'}
        for i in arc:
            classes[i] = C
    return tuple(classes)


def decode(word, classes):
    n = len(word)
    orientation = [None] * n
    labels = [None] * n
    rank = {'S': 0, 'M': 1, 'T': 2}
    for C, arc in class_arcs(classes):
        m = len(arc)
        code = [word[i] for i in arc]
        if C == 'M':
            assert code[0] == 'v' and set(code) <= set('uv')
            for i in arc:
                labels[i] = 'N'
            for k in range(1, m):
                orientation[arc[k]] = int(code[k] == 'u')
            continue
        if C == 'T':
            code = ['u' if x == 'v' else x for x in code]
        assert m >= 2 and code[0] in 'wz' and code[-1] == 'u'
        active = 'A' if C == 'S' else 'B'
        orientation[arc[1]] = int(code[0] == 'w')
        for k in range(1, m - 1):
            prev = orientation[arc[k]]
            nex = 1 - prev if code[k] == 'u' else prev
            orientation[arc[k + 1]] = nex
            if prev == nex:
                labels[arc[k]] = active if code[k] == 'w' else 'N'
            elif C == 'S':
                labels[arc[k]] = 'A' if prev == 0 else 'N'
            else:
                labels[arc[k]] = 'B' if prev == 1 else 'N'
        first, last = orientation[arc[1]], orientation[arc[-1]]
        labels[arc[0]] = ('A' if first else 'N') if C == 'S' else ('N' if first else 'B')
        labels[arc[-1]] = ('N' if last else 'A') if C == 'S' else ('B' if last else 'N')
    for i in range(n):
        if classes[i - 1] != classes[i]:
            orientation[i] = int(rank[classes[i - 1]] > rank[classes[i]])
    assert None not in orientation and None not in labels
    return tuple(orientation), tuple(labels)


def main(max_n):
    print('n no-cut all-M all-S all-T mixed configurations distinct-images round-trips')
    for n in range(2, max_n + 1):
        counts = Counter()
        mixed_words = set()
        for letters in product('uv wz'.replace(' ', ''), repeat=n):
            word = ''.join(letters)
            classes = block_classes(word)
            if classes is None:
                counts['no-cut'] += 1
            elif len(set(classes)) == 1:
                counts[classes[0]] += 1
            else:
                counts['mixed'] += 1
                orientation, labels = decode(word, classes)
                outs, ins = ring_graph(orientation)
                assert valid(labels, outs, ins)
                assert get_classes(orientation, labels) == classes
                assert encode(orientation, labels, classes) == word
                mixed_words.add(word)
        images = set()
        configurations = 0
        for orientation in product((0, 1), repeat=n):
            outs, ins = ring_graph(orientation)
            for labels in product('ANB', repeat=n):
                if not valid(labels, outs, ins):
                    continue
                classes = get_classes(orientation, labels)
                if len(set(classes)) == 1:
                    continue
                configurations += 1
                word = encode(orientation, labels, classes)
                assert block_classes(word) == classes
                assert decode(word, classes) == (orientation, labels)
                assert word not in images
                images.add(word)
        assert images == mixed_words
        assert [counts[x] for x in ('no-cut', 'M', 'S', 'T', 'mixed')] == [
            2**n + 1, 2**n - 1, 3**n - 2**n - 1,
            3**n - 2**n - 1, 4**n - 2 * 3**n + 2]
        print(n, *(counts[x] for x in ('no-cut', 'M', 'S', 'T', 'mixed')),
              configurations, len(images), 'PASS', flush=True)


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
