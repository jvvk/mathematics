"""Reproduce the width-six obstruction with only Python and check.py."""
from collections import Counter
import signal
from check import inventory, neighbors, orientations


def admissible(piece):
    # Coordinates are column and row. Occupied rows start at zero.
    last = max(y for x, y in piece)
    empty = {(x, y) for y in range(-1, last+2) for x in range(6)} - piece
    while empty:
        start = len(empty)
        stack = [empty.pop()]
        while stack:
            for q in neighbors(stack.pop()):
                if q in empty:
                    stack.append(q)
                    empty.remove(q)
        if (start - len(empty)) % 3:
            return False
    return True


def contacts(shape):
    raw = best = -1
    for t in set(orientations(shape)):
        for dx in range(6 - max(x for x, y in t)):
            piece = {(x+dx, y) for x, y in t}
            count = sum(x in (0, 5) for x, y in piece)
            raw = max(raw, count)
            if count > best and admissible(piece):
                best = count
    if best < 0:
        raise ValueError(f'no placement for {shape}')
    return raw, best


def prove(shapes):
    pairs = [contacts(s) for s in shapes]
    hist = Counter(b for a, b in pairs)
    counts = [hist[k] for k in range(10)]
    total = sum(b for a, b in pairs)
    required = 2 * (9 * len(pairs) // 6)
    print('n=9 width=6 pieces=', len(pairs), 'histogram=', counts)
    print('unfiltered=', sum(a for a, b in pairs), 'filtered=', total,
          'required=', required, 'deficit=', required-total)
    if counts != [3,140,373,351,211,106,42,17,4,1] or not total < required:
        raise ValueError('unexpected result')


if __name__ == '__main__':
    signal.alarm(30)
    prove(inventory(9))
