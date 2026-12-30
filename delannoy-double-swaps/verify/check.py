#!/usr/bin/env python3
"""Exhaustive small cases for Delannoy 1304. Run with python3 check.py."""
from math import factorial, gcd
from operator import itemgetter

if not __debug__:
    raise SystemExit("run without -O: the checks are assert statements")


def enumerate_group(m, p):
    # A tuple lists the labels at the positions, starting from the identity.
    # Applying both exchanges in order also defines the overlapping cases.
    identity = tuple(range(m))
    if m == 1:
        return {identity}
    moves = []
    for i in range(m):
        order = list(identity)
        for j in (i, i + p):
            a, b = j % m, (j + 1) % m
            order[a], order[b] = order[b], order[a]
        moves.append(itemgetter(*order))
    seen = {identity}
    stack = [identity]
    while stack:
        state = stack.pop()
        for move in moves:
            nxt = move(state)
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return seen


def projective_group(square_only):
    # Use the affine and non-affine normal forms over F_5. None denotes infinity.
    labels = (1, 4, 3, 2, 0, None)
    result = set()
    for a in range(5):
        for c in ((1, 4) if square_only else (1, 2, 3, 4)):
            result.add(tuple(labels.index(None if x is None else (a + c*x) % 5)
                             for x in labels))
            for b in range(5):
                def f(x):
                    if x is None:
                        return a
                    if x == b:
                        return None
                    return (a + c*pow(x-b, -1, 5)) % 5
                result.add(tuple(labels.index(f(x)) for x in labels))
    return result


def canonical(state):
    j = state.index(0)
    return state[j:] + state[:j]


def check(m, p):
    group = enumerate_group(m, p)
    e = tuple(range(m))
    rotations = [e[i:] + e[:i] for i in range(m)]
    common = sum(r in group for r in rotations)
    # Count actual circular arrangements by keeping label 0 in front.
    circular = len({canonical(state) for state in group})
    assert circular * common == len(group)

    # Predictions enter only after enumeration.
    if m <= 2 or p == 0:
        assert len(group) == circular == common == 1
    else:
        assert common == m // gcd(m, 2)
        if 2*p == m:
            assert len(group) == 2**(p-1) * factorial(p)
            assert all(all(state[i+p] == (state[i]+p) % m for i in range(p))
                       and sum(x >= p for x in state[:p]) % 2 == 0
                       for state in group)
        elif (m, p) == (6, 2):
            assert group == projective_group(True)
            assert {s[j:] + s[:j] for s in group for j in range(m)} == projective_group(False)
        else:
            # All moves are even, so equality of orders suffices.
            assert len(group) == factorial(m) // 2
    return len(group), common, circular


if __name__ == '__main__':
    print('m p     |G|  rotations_in_G  circular')
    for m in range(1, 10):
        for p in range(m//2 + 1):  # p and -p give inverse generators up to reindexing
            order, common, circular = check(m, p)
            print(f'{m} {p} {order:7} {common:15} {circular:9}')
