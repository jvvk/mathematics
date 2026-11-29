#!/usr/bin/env python3
"""Independent exhaustive checks of factorial.tex; Python 3.11+, stdlib only.

No paper implementation or external code is used. Graphs are successor tuples:
entry i-1 is the head of the arrow from i, or 0 if there is no arrow.
Sequences and walks are generated from their definitions; target graphs are
generated separately by choosing each tail's optional, previously unused head.
Run: python3 codex_check.py [--max-n N] (default 8).
All mathematical checks use exact integers. Times are informational only.
"""

import argparse
from collections import Counter
from itertools import product
from math import comb, factorial
import sys
from time import perf_counter

if not __debug__:
    raise SystemExit("FAIL: assertions are required; refuse to run under python -O")
if sys.version_info < (3, 11):
    raise SystemExit("FAIL: Python 3.11 or newer is required")


def walks(j, m):
    """Distinct S/J words, including distinct moves with equal destinations."""
    if m == 0:
        yield ""
        return
    for rest in walks(j, m - 1):
        yield "S" + rest
    for rest in walks(j, j[m - 1]):
        yield "J" + rest


def walk_weight(j, word):
    m = len(j)
    jumps = cycles = 0
    for move in word:
        assert m > 0, ("walk continues below zero", j, word)
        if move == "S":
            cycles += (j[m - 1] == 0)
            m -= 1
        else:
            assert move == "J", ("unknown move", move)
            jumps += 1
            m = j[m - 1]
    assert m == 0, ("walk does not finish at zero", j, word)
    return jumps, cycles


def theta(j, word):
    """The paper's recursive map, including ordered-list decoding and lifting."""
    def build(n, pos):
        if n == 0:
            return [], pos
        move = word[pos]
        if move == "S":
            h, end = build(n - 1, pos + 1)
            x = j[n - 1]
            if x == 0:
                h.append(n)
            else:
                old_head = h[x - 1]
                h[x - 1] = n
                h.append(old_head)
            return h, end
        assert move == "J", ("unknown map move", move)
        k = j[n - 1]
        unused = list(range(1, n))
        path = [n]
        for m in range(n - 1, k, -1):
            path.append(unused.pop(j[m - 1]))
        h, end = build(k, pos + 1)
        g = [0] * n
        for a, b in enumerate(h):
            if b:
                g[unused[a] - 1] = unused[b - 1]
        for a, b in zip(path, path[1:]):
            g[a - 1] = b
        return g, end

    g, end = build(len(j), 0)
    assert end == len(word), ("map leaves unused moves", j, word, end)
    return tuple(g)


def graph_weight(g):
    """Validate degrees, then traverse path and cycle components directly."""
    n = len(g)
    incoming = 0
    for b in g:
        assert 0 <= b <= n, ("head outside vertex set", g)
        if b:
            bit = 1 << (b - 1)
            assert not incoming & bit, ("two arrows enter a vertex", g)
            incoming |= bit
    seen = 0
    paths = cycles = 0
    for a in range(1, n + 1):
        if not incoming & (1 << (a - 1)):
            paths += 1
            b = a
            while b:
                bit = 1 << (b - 1)
                assert not seen & bit, ("path meets an earlier component", g)
                seen |= bit
                b = g[b - 1]
    for a in range(1, n + 1):
        if not seen & (1 << (a - 1)):
            cycles += 1
            b = a
            while not seen & (1 << (b - 1)):
                assert b != 0, ("remaining component is not a cycle", g)
                seen |= 1 << (b - 1)
                b = g[b - 1]
            assert b == a, ("cycle does not return to its start", g)
    assert seen == (1 << n) - 1, ("missed vertices", g)
    return paths, cycles


def graphs(n):
    """All partial injections, independently of theta and its decomposition."""
    heads = [0] * n

    def visit(a, used):
        if a == n:
            yield tuple(heads)
            return
        heads[a] = 0
        yield from visit(a + 1, used)
        for b in range(1, n + 1):
            bit = 1 << (b - 1)
            if not used & bit:
                heads[a] = b
                yield from visit(a + 1, used | bit)

    yield from visit(0, 0)


def graph_code(g):
    """Collision-free fixed-length base-(n+1) code; zero denotes no arrow."""
    code = 0
    for b in g:
        code = code * (len(g) + 1) + b
    return code


def label(j, refined):
    """Tree-label recurrence, evaluated as a sparse integer polynomial."""
    labels = [Counter({(0, 0): 1})]
    for m, k in enumerate(j, 1):
        current = Counter()
        shift = int(refined and k == 0)
        for (p, c), count in labels[m - 1].items():
            current[p, c + shift] += count
        for (p, c), count in labels[k].items():
            current[p + 1, c] += count
        labels.append(current)
    return labels[-1]


def path_closed_form(n):
    return [comb(n, p) ** 2 * factorial(n - p) for p in range(n + 1)]


def laguerre_closed_form(n):
    """n! L_n^(t-1)(-q): [q^p] = C(n,p) product(t+p,...,t+n-1).

    Expanded using only integer polynomial multiplication, including n=p=0.
    """
    result = Counter()
    for p in range(n + 1):
        coefficients = [comb(n, p)]
        for a in range(p, n):
            new = [0] * (len(coefficients) + 1)
            for c, value in enumerate(coefficients):
                new[c] += a * value
                new[c + 1] += value
            coefficients = new
        for c, value in enumerate(coefficients):
            if value:
                result[p, c] = value
    return result


def egf_closed_form(n):
    """Extract the asserted EGF's coefficient using compositions of n.

    e^(qx/(1-x))/(1-x): for p>0, choose the positive sizes of p
    ordered paths and a nonnegative residual size for the last factor.
    """
    result = [factorial(n)]
    for p in range(1, n + 1):
        numerator = factorial(n) * sum(comb(s - 1, p - 1)
                                      for s in range(p, n + 1))
        assert numerator % factorial(p) == 0, ("nonintegral EGF coefficient", n, p)
        result.append(numerator // factorial(p))
    return result


def check_n(n, earlier):
    start = perf_counter()
    image = set()
    source_counts = Counter()
    vertices = pairs = 0
    for j in product(*(range(m) for m in range(1, n + 1))):
        vertices += 1
        local = Counter()
        for word in walks(j, n):
            pairs += 1
            weight = walk_weight(j, word)
            local[weight] += 1
            g = theta(j, word)
            assert len(g) == n, ("map has wrong vertex set", n, j, word, g)
            assert graph_weight(g) == weight, ("weight not preserved", n, j, word, g, weight)
            code = graph_code(g)
            assert code not in image, ("map is not injective", n, j, word, g)
            image.add(code)
        assert local == label(j, True), ("refined label differs from walks", n, j)
        univariate = Counter()
        for (p, c), count in local.items():
            univariate[p, 0] += count
        assert univariate == label(j, False), ("original label differs from walks", n, j)
        source_counts.update(local)
    assert vertices == factorial(n), ("wrong tree-vertex count", n, vertices)
    target_counts = Counter()
    targets = 0
    for g in graphs(n):
        targets += 1
        code = graph_code(g)
        assert code in image, ("target graph missing or repeated", n, g)
        image.remove(code)
        target_counts[graph_weight(g)] += 1
    assert not image, ("map image contains non-target graphs", n, len(image))
    assert source_counts == target_counts, ("bivariate counts differ", n)
    counts = [sum(v for (p0, c), v in target_counts.items() if p0 == p)
              for p in range(n + 1)]
    assert counts == path_closed_form(n), ("path closed form differs", n, counts, path_closed_form(n))
    assert counts == egf_closed_form(n), ("EGF differs", n, counts)
    assert target_counts == laguerre_closed_form(n), ("Laguerre formula differs", n, target_counts)
    assert sum(counts) == pairs == targets, ("total counts differ", n)
    if n:
        recurrence = Counter({p: n * earlier[n - 1][p] for p in range(n)})
        for k in range(n):
            factor = factorial(n - 1) // factorial(k)
            for p, value in enumerate(earlier[k]):
                recurrence[p + 1] += factor * value
        assert counts == [recurrence[p] for p in range(n + 1)], ("first-move recurrence differs", n)
    print(f"n={n} vertices={vertices} pairs=graphs={pairs} paths={counts} "
          f"bijection+weights+labels+formulas=PASS seconds={perf_counter()-start:.3f}", flush=True)
    return counts


def check_examples():
    # All seven table rows, and the worked n=5 example, transcribed from the paper.
    examples = [((0, 0), "SS", (1, 2)), ((0, 1), "SS", (2, 1)),
                ((0, 0), "SJ", (0, 2)), ((0, 1), "SJ", (2, 0)),
                ((0, 0), "J", (0, 1)), ((0, 1), "JS", (1, 0)),
                ((0, 1), "JJ", (0, 0)),
                ((0, 1, 1, 2, 3), "JSSS", (4, 1, 0, 2, 3))]
    for j, word, expected in examples:
        assert theta(j, word) == expected, ("paper example differs", j, word, expected)
    figure_labels = [((0, 1, 2), [1, 3, 3, 1]),
                     ((0, 1, 1), [1, 3, 2]), ((0, 1, 0), [1, 3, 1]),
                     ((0, 0, 2), [1, 3, 2]), ((0, 0, 1), [1, 3, 1]),
                     ((0, 0, 0), [1, 3])]
    for j, expected in figure_labels:
        actual = label(j, False)
        assert actual == Counter({(p, 0): value for p, value in enumerate(expected)}), (
            "height-three figure label differs", j, actual, expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8)
    args = parser.parse_args()
    assert args.max_n >= 0, "--max-n must be nonnegative"
    start = perf_counter()
    check_examples()
    earlier = []
    for n in range(args.max_n + 1):
        earlier.append(check_n(n, earlier))
    print(f"Checked n=0..{args.max_n}; total_seconds={perf_counter()-start:.3f}", flush=True)
    print("ALL CHECKS PASS", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (AssertionError, IndexError, ValueError, RecursionError) as error:
        print(f"FAIL: {error}", file=sys.stderr, flush=True)
        sys.exit(1)
