#!/usr/bin/env python3
"""Independent exhaustive checker for internal.tex; Python 3.11+, stdlib only.

Run: python3 codex_check.py [--max-n N]
No external files, third-party code, numerical approximations, or paper-derived
counting formulas are used to generate triangulations or to implement either map.
A triangulation is a sorted tuple of its triangles (sorted vertex triples).
Generation tries every possible third vertex at the root edge, recursively.
Boundary words are read at vertices, as in Definition 4, not via a tree formula.

For each source pair, explicitly consume its image from an independently
constructed target set and check the paper's inverse. Thus every source and
every target is checked, and both injectivity and surjectivity are checked.
Additional checks cover the walk lemmas, all illustrated examples, mirror types,
the five-region/path triangle weight, and the binary-tree interpretation.
Only elapsed times use floating point; all mathematical arithmetic is integer.
"""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
import sys
import traceback
from time import perf_counter

if not __debug__:
    sys.exit('FAIL: assertions are required; do not run with python3 -O or -OO')


def reflect_word(w):
    return w.translate(str.maketrans('UD', 'DU'))


def is_dyck(w):
    height = 0
    for letter in w:
        assert letter in 'UD', ('invalid letter', w)
        height += 1 if letter == 'U' else -1
        if height < 0:
            return False
    return height == 0


@cache
def triangulations(x, y):
    if y == x + 1:
        return ((),)
    return tuple(
        tuple(sorted(((x, c, y),) + left + right))
        for c in range(x + 1, y)
        for left in triangulations(x, c)
        for right in triangulations(c, y)
    )


def region(t, x, y):
    return tuple(tri for tri in t if x <= tri[0] and tri[2] <= y)


def root(t, x, y):
    candidates = [tri for tri in t if tri[0] == x and tri[2] == y]
    assert len(candidates) == 1, ('root triangle not unique', x, y, t)
    return candidates[0]


def boundary_word(t, x, y):
    """Definition: a D at each middle vertex, then U's at smallest vertices."""
    smallest = Counter(tri[0] for tri in t)
    middle = Counter(tri[1] for tri in t)
    assert all(middle[z] == 1 for z in range(x + 1, y)), ('middle lemma', t)
    assert middle[x] == middle[y] == 0, ('endpoint middle', t)
    return ''.join('D' * middle[z] + 'U' * smallest[z]
                   for z in range(x, y + 1))


def decode_dyck(w, x):
    """Corollary 6: first-return construction; return triangles on [x,y]."""
    assert is_dyck(w), ('inverse requires Dyck word', w)
    if not w:
        return (), x + 1
    height = 0
    stop = None
    for j, letter in enumerate(w, 1):
        height += 1 if letter == 'U' else -1
        if height == 0:
            stop = j
            break
    assert stop is not None and w[0] == 'U'
    a, b = w[1:stop - 1], w[stop:]
    c = x + 1 + a.count('U')
    left, left_end = decode_dyck(a, x)
    right, y = decode_dyck(b, c)
    assert left_end == c
    return tuple(sorted(((x, c, y),) + left + right)), y


def internal(tri, n):
    """Direct definition: none of the triangle's edges is a polygon edge."""
    a, b, c = tri
    return all(v - u != 1 and (u, v) != (0, n + 1)
               for u, v in ((a, b), (b, c), (a, c)))


def path_to(t, delta, n):
    x, y = 0, n + 1
    path = []
    while True:
        tri = root(t, x, y)
        if tri == delta:
            return path
        c = tri[1]
        if delta[2] <= c:
            path.append(('L', tri, (c, y)))
            y = c
        else:
            assert delta[0] >= c, ('triangle straddles root split', tri, delta)
            path.append(('R', tri, (x, c)))
            x = c


def mirror(t, delta, n):
    def flip(tri):
        return tuple(n + 1 - v for v in reversed(tri))
    return tuple(sorted(map(flip, t))), flip(delta)


def phi(t, delta, n):
    """The displayed geometric forward map, for type R only."""
    path = path_to(t, delta, n)
    assert path and path[-1][0] == 'R', ('Phi domain', t, delta)
    a, c, b = path[-1][1]
    assert delta[0] == c and delta[2] == b
    y = delta[1]
    u = root(t, c, y)[1]
    v = root(t, y, b)[1]
    excursions = []
    covered = [path[-1][1], delta, (c, u, y), (y, v, b)]
    weight = 0
    for direction, tri, (h, j) in path[:-1]:
        piece = region(t, h, j)
        w = boundary_word(piece, h, j)
        excursions.append('U' + w + 'D' if direction == 'L'
                          else 'D' + reflect_word(w) + 'U')
        covered.extend((tri,) + piece)
        weight += 1 + len(piece)
    blocks = []
    for h, j in ((a, c), (c, u), (u, y), (y, v), (v, b)):
        piece = region(t, h, j)
        blocks.append('D' + reflect_word(boundary_word(piece, h, j)))
        covered.extend(piece)
        weight += len(piece)
    assert tuple(sorted(covered)) == t, ('six-piece partition', t, delta)
    assert weight == n - 4, ('decomposition triangle weight', weight, n)
    w = ''.join(excursions + blocks)
    assert w.count('U') == weight, ('map does not preserve weight', w, weight)
    return w


def cut_last_visits(w):
    heights = [0]
    for letter in w:
        assert letter in 'UD'
        heights.append(heights[-1] + (1 if letter == 'U' else -1))
    assert heights[-1] == -5, ('last-visit domain', w)
    last = {height: j for j, height in enumerate(heights)}
    stops = [last[-j] for j in range(6)]
    assert stops == sorted(stops) and len(set(stops)) == 6
    bridge = w[:stops[0]]
    valleys = []
    for j in range(5):
        assert w[stops[j]] == 'D'
        valley = w[stops[j] + 1:stops[j + 1]]
        assert is_dyck(reflect_word(valley)), ('last-visit valley', w, valley)
        valleys.append(valley)
    assert bridge + ''.join('D' + e for e in valleys) == w
    return bridge, valleys


def cut_excursions(bridge):
    height, start = 0, 0
    pieces = []
    for j, letter in enumerate(bridge, 1):
        height += 1 if letter == 'U' else -1
        if height == 0:
            e = bridge[start:j]
            direction = 'L' if e[0] == 'U' else 'R'
            assert e[-1] == ('D' if direction == 'L' else 'U')
            inside = e[1:-1] if direction == 'L' else reflect_word(e[1:-1])
            assert is_dyck(inside), ('excursion interior', e)
            pieces.append((direction, inside))
            start = j
    assert height == 0 and start == len(bridge), ('bridge domain', bridge)
    return pieces


def psi(w):
    """The paper's inverse, constructing the polygon from the inside out."""
    bridge, valleys = cut_last_visits(w)
    pieces = cut_excursions(bridge)
    words = [reflect_word(e) for e in valleys]
    positions = [0]
    for a_word in words:
        positions.append(positions[-1] + a_word.count('U') + 1)
    a, c, u, y, v, b = positions
    triangles = [(a, c, b), (c, y, b), (c, u, y), (y, v, b)]
    delta = (c, y, b)
    for word, x, end in zip(words, positions, positions[1:]):
        part, actual_end = decode_dyck(word, x)
        assert actual_end == end
        triangles.extend(part)
    h, j = a, b
    for direction, inside in reversed(pieces):
        steps = inside.count('U') + 1
        if direction == 'L':
            part, end = decode_dyck(inside, j)
            assert end == j + steps
            triangles.append((h, j, end))
            j = end
        else:
            part, end = decode_dyck(inside, h - steps)
            assert end == h
            triangles.append((h - steps, h, j))
            h -= steps
        triangles.extend(part)
    t = tuple(sorted(tuple(z - h for z in tri) for tri in triangles))
    delta = tuple(z - h for z in delta)
    n = w.count('U') + 4
    assert j - h == n + 1 and len(t) == n, ('inverse size', w)
    assert internal(delta, n), ('inverse not internal', w, delta)
    assert path_to(t, delta, n)[-1][0] == 'R', ('inverse wrong type', w)
    return t, delta


def words_with_counts(up, down):
    """Enumerate by positions, without using binomial counts as a generator."""
    for positions in combinations(range(up + down), up):
        letters = ['D'] * (up + down)
        for j in positions:
            letters[j] = 'U'
        yield ''.join(letters)


def catalan(n):
    return comb(2 * n, n) // (n + 1)


def check_geometry(t, n):
    assert len(t) == n and len(set(t)) == n
    edges = Counter(edge for tri in t for edge in combinations(tri, 2))
    assert all(0 <= a < b < c <= n + 1 for a, b, c in t)
    sides = {(j, j + 1) for j in range(n + 1)} | {(0, n + 1)}
    assert sides <= edges.keys(), ('missing boundary side', t)
    assert all(count == (1 if edge in sides else 2)
               for edge, count in edges.items()), ('edge incidence', t)
    diagonals = sorted(edges.keys() - sides)
    assert len(diagonals) == n - 1
    assert not any(a < c < b < d or c < a < d < b
                   for (a, b), (c, d) in combinations(diagonals, 2)), ('crossing', t)


def check_examples():
    # Figure 2: read the listed chords independently as actual triangles.
    octagon = ((0, 1, 7), (1, 2, 4), (1, 4, 7),
               (2, 3, 4), (4, 5, 7), (5, 6, 7))
    assert boundary_word(octagon, 0, 7) == 'UDUUDUDDUDUD'
    bridge = 'UUDDDUUDDDUU'
    assert cut_excursions(bridge) == [('L', 'UD'), ('R', ''),
                                         ('L', ''), ('R', 'UD')]
    last_visit_example = 'UDDU' + 'D' + 'DU' + 'D' + 'D' + 'DDUU' + 'D' + 'D' + 'DU'
    assert cut_last_visits(last_visit_example) == ('UDDU', ['DU', '', 'DDUU', '', 'DU'])
    t = ((0, 1, 8), (1, 2, 7), (1, 7, 8), (2, 3, 5),
         (2, 5, 7), (3, 4, 5), (5, 6, 7))
    assert phi(t, (2, 5, 7), 7) == 'DUUDDDDDUDD'
    assert psi('DUUDDDDDUDD') == (t, (2, 5, 7))
    hex_t, hex_delta = psi('DDDDD')
    assert hex_delta == (1, 3, 5)
    assert mirror(hex_t, hex_delta, 4)[1] == (0, 2, 4)


def check_walks(m):
    # Exhaust all bridges, all Dyck words, and all last-visit target words.
    bridges = list(words_with_counts(m, m))
    assert len(bridges) == comb(2 * m, m)
    dyck_count = 0
    for bridge in bridges:
        pieces = cut_excursions(bridge)
        rebuilt = ''.join('U' + a + 'D' if side == 'L'
                          else 'D' + reflect_word(a) + 'U' for side, a in pieces)
        assert rebuilt == bridge
        dyck_count += is_dyck(bridge)
    assert dyck_count == catalan(m)
    count = 0
    for w in words_with_counts(m, m + 5):
        cut_last_visits(w)
        count += 1
    assert count == comb(2 * m + 5, m)


def check_small_diagonal_enumeration(n):
    """Independent geometric exhaustion: try all sets of n-1 diagonals."""
    diagonals = [(a, b) for a in range(n + 2) for b in range(a + 2, n + 2)
                 if (a, b) != (0, n + 1)]
    boundary = {(j, j + 1) for j in range(n + 1)} | {(0, n + 1)}
    found = set()
    for chosen in combinations(diagonals, n - 1):
        if any(a < c < b < d or c < a < d < b
               for (a, b), (c, d) in combinations(chosen, 2)):
            continue
        edges = boundary | set(chosen)
        t = tuple((a, b, c) for a, b, c in combinations(range(n + 2), 3)
                  if {(a, b), (a, c), (b, c)} <= edges)
        check_geometry(t, n)
        found.add(t)
    assert found == set(triangulations(0, n + 1)), ('diagonal exhaustion', n)


def check_n(n):
    started = perf_counter()
    all_t = triangulations(0, n + 1)
    assert len(all_t) == len(set(all_t)) == catalan(n), ('Catalan count', n, len(all_t))
    targets = (set(words_with_counts(n - 4, n + 1)) if n >= 4 else set())
    remaining = {'L': targets.copy(), 'R': targets.copy()}
    counts = Counter()
    boundary_words = set()
    binary_nodes = 0
    geometric_deltas = Counter()
    for t in all_t:
        check_geometry(t, n)
        w = boundary_word(t, 0, n + 1)
        assert is_dyck(w) and w.count('U') == n, ('boundary word', n, t, w)
        assert w not in boundary_words, ('boundary word collision', n, w)
        boundary_words.add(w)
        assert decode_dyck(w, 0) == (t, n + 1), ('boundary inverse', n, t)
        rt = root(t, 0, n + 1)
        for delta in t:
            a, c, b = delta
            # Tree children are present precisely when the subregions have triangles.
            tree_internal = (delta != rt and bool(region(t, a, c))
                             and bool(region(t, c, b)))
            binary_nodes += tree_internal
            is_internal = internal(delta, n)
            assert is_internal == tree_internal, ('binary tree remark', n, t, delta)
            if not is_internal:
                continue
            geometric_deltas[delta] += 1
            path = path_to(t, delta, n)
            side = path[-1][0]
            mt, md = mirror(t, delta, n)
            assert internal(md, n) and path_to(mt, md, n)[-1][0] != side, ('mirror type', n)
            assert mirror(mt, md, n) == (t, delta), ('mirror involution', n)
            r_t, r_delta = (t, delta) if side == 'R' else (mt, md)
            out = phi(r_t, r_delta, n)
            assert len(out) == 2 * n - 3 and out.count('U') == n - 4 and out.count('D') == n + 1, ('target weight', n, out)
            assert out in remaining[side], ('map collision or outside target', n, side, out)
            remaining[side].remove(out)
            inverse = psi(out)
            assert inverse == (r_t, r_delta), ('inverse-source round trip', n, t, delta, out, inverse)
            recovered = inverse if side == 'R' else mirror(*inverse, n)
            assert recovered == (t, delta), ('full inverse', n, side, out)
            # Explicit target round trip, in addition to source equality.
            assert phi(*inverse, n) == out, ('inverse-target round trip', n, out)
            counts[side] += 1
    assert len(boundary_words) == catalan(n)
    assert not remaining['L'] and not remaining['R'], ('not surjective', n)
    total = sum(counts.values())
    assert binary_nodes == total
    if n >= 4:
        expected = 2 * comb(2 * n - 3, n - 4)
        assert total == expected, ('binomial total', n, total, expected)
        assert total == (n + 2) * catalan(n - 1) - 2 * catalan(n), ('Catalan total', n, total)
        assert counts['L'] == counts['R'] == comb(2 * n - 3, n - 4), ('type counts', n, counts)
        if n == 4:
            assert set(geometric_deltas) == {(0, 2, 4), (1, 3, 5)}
        if n == 5:
            assert len(geometric_deltas) == 7 and set(geometric_deltas.values()) == {2}
        check_walks(n - 4)
    else:
        assert total == 0, ('unexpected small internal triangle', n, total)
    if n <= 5:
        check_small_diagonal_enumeration(n)
    # The GF remark: a bridge and five Dyck words contribute total semilength n-4.
    if n >= 4:
        coefficients = [comb(2 * j, j) for j in range(n - 3)]
        for _ in range(5):
            coefficients = [sum(coefficients[k] * catalan(j - k) for k in range(j + 1))
                            for j in range(n - 3)]
        assert coefficients[n - 4] == counts['R'], ('generating function coefficient', n)
    elapsed = perf_counter() - started
    print(f'n={n}: triangulations={len(all_t)} internal={total} '
          f'L={counts["L"]} R={counts["R"]}; all checks pass ({elapsed:.3f}s)', flush=True)
    # Keep only caches used for this size, rather than accumulating all translates.
    triangulations.cache_clear()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-n', type=int, default=12,
                        help='exhaust sizes 1 through N (default: %(default)s)')
    args = parser.parse_args()
    assert args.max_n >= 1, '--max-n must be at least 1'
    started = perf_counter()
    check_examples()
    for n in range(1, args.max_n + 1):
        try:
            check_n(n)
        except AssertionError as exc:
            frame = traceback.extract_tb(exc.__traceback__)[-1]
            detail = str(exc) or frame.line
            raise AssertionError(f'n={n}: {frame.name}, line {frame.lineno}: {detail}') from None
    print(f'Runtime: {perf_counter() - started:.3f}s', flush=True)
    print('ALL CHECKS PASS', flush=True)


if __name__ == '__main__':
    try:
        main()
    except AssertionError as exc:
        # Only a failed check is reported as FAIL; any other exception propagates with its traceback, so the
        # mutation suite (fail_pattern) cannot count a crash as a rejection.
        frame = traceback.extract_tb(exc.__traceback__)[-1]
        detail = str(exc) or frame.line
        sys.exit(f'FAIL: assertion: {frame.name}, line {frame.lineno}: {detail}')
