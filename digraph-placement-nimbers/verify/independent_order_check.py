"""Independent recursive game-order checks; Python integers, no numeric approximation."""
from functools import cache
from itertools import product
import sys

if not __debug__:
    sys.exit("FAIL: run without -O; this check relies on assert")

forms = []
form_ids = {}


def intern(left, right):
    key = (frozenset(left), frozenset(right))
    if key not in form_ids:
        form_ids[key] = len(forms)
        forms.append(key)
    return form_ids[key]


nim = []
for k in range(67):
    nim.append(intern(nim, nim))


@cache
def leq(x, y):
    # Standard recursive definition of the short-game partial order.
    return (not any(leq(y, xl) for xl in forms[x][0])
            and not any(leq(yr, x) for yr in forms[y][1]))


def graph_value(rows, blue):
    @cache
    def visit(s):
        left, right = [], []
        lb = lr = 0
        for v, deleted in enumerate(rows):
            if s >> v & 1:
                g, b, r = visit(s & ~deleted)
                if blue >> v & 1:
                    left.append(g)
                    lb = max(lb, 1 + b)
                else:
                    right.append(g)
                    lr = max(lr, 1 + r)
        return intern(left, right), lb, lr
    return visit((1 << len(rows)) - 1)


def audit(rows, blue, kmax):
    g, lb, lr = graph_value(rows, blue)
    upper = [leq(g, nim[k]) for k in range(kmax + 1)]
    instances = 0
    for m in range(1, kmax + 1):
        for j in range(m):
            if upper[m] and not upper[j]:
                instances += 1
                assert lb >= j + 1, (rows, blue, m, j, lb)
    equal = []
    for k in range(kmax + 1):
        if upper[k] and leq(nim[k], g):
            equal.append(k)
            assert min(blue.bit_count(), len(rows) - blue.bit_count(), lb, lr) >= k
    return instances, equal


for n in range(5):
    arcs = [(v, w) for v in range(n) for w in range(n) if v != w]
    positions = instances = 0
    for bits in product((0, 1), repeat=len(arcs)):
        rows = [1 << v for v in range(n)]
        for bit, (v, w) in zip(bits, arcs):
            rows[v] |= bit << w
        for b in range(n + 1):
            count, _ = audit(rows, (1 << b) - 1, 8)
            positions += 1
            instances += count
    print(f"recursive_order n={n} graphs={positions} lemma_instances={instances} violations=0")


def stack(n):
    return [((1 << (2*n)) - 1) ^ ((1 << (2*(v//2))) - 1)
            for v in range(2*n)], sum(1 << (2*i) for i in range(n))


for n in range(65):
    rows, blue = stack(n)
    g, lb, lr = graph_value(rows, blue)
    assert g == nim[n] and lb == lr == n
print("ordered_pair_constructions n=0..64 exact_literal_nimber_and_runs=PASS")

for n in range(1, 9):
    rows, blue = stack(n)
    positions = instances = 0
    # Every single-arc toggle, every colour flip, and every vertex deletion.
    for v in range(2*n):
        for w in range(2*n):
            if v != w:
                changed = rows.copy()
                changed[v] ^= 1 << w
                count, _ = audit(changed, blue, n + 2)
                positions += 1
                instances += count
        count, eq = audit(rows, blue ^ (1 << v), n + 2)
        assert n not in eq
        positions += 1
        instances += count
        # Reindex the induced graph after deleting v.
        keep = [w for w in range(2*n) if w != v]
        changed = [sum(((rows[w] >> z) & 1) << i for i, z in enumerate(keep))
                   for w in keep]
        new_blue = sum(((blue >> z) & 1) << i for i, z in enumerate(keep))
        count, eq = audit(changed, new_blue, n + 2)
        assert n not in eq
        positions += 1
        instances += count
    print(f"stack_single_mutations n={n} graphs={positions} lemma_instances={instances} violations=0")
print("ALL RECURSIVE ORDER CHECKS PASSED")
