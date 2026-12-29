"""Check a board of whitespace-separated tile labels. With --table, export solver input."""
import sys
import signal
from collections import defaultdict

def neighbors(p):
    x,y = p
    yield x+1,y
    yield x-1,y
    yield x,y+1
    yield x,y-1

def normalize(cells):
    a = min(x for x,y in cells)
    b = min(y for x,y in cells)
    return tuple(sorted((x-a,y-b) for x,y in cells))

def orientations(shape):
    for i in range(4):
        yield normalize(shape)
        yield normalize([(-x,y) for x,y in shape])
        shape = [(-y,x) for x,y in shape]

def canon(shape):
    return min(orientations(shape))

def hole_free(shape):
    region = {(x,y) for x in range(-1,2+max(a for a,b in shape))
                    for y in range(-1,2+max(b for a,b in shape))}
    region.difference_update(shape)
    stack = [(-1,-1)]
    while stack:
        q = stack.pop()
        if q in region:
            region.remove(q)
            stack.extend(neighbors(q))
    return not region

def inventory(n):
    shapes = {((0,0),)}
    for k in range(2,n+1):
        shapes = {canon(s+(q,)) for s in shapes
                  for q in set().union(*(neighbors(p) for p in s)).difference(s)}
    return sorted(s for s in shapes if hole_free(s))

def check(path, n, expected=None):
    with open(path) as f:
        grid = [row.split() for row in f]
    if not grid or not grid[0] or any(len(r)!=len(grid[0]) for r in grid):
        raise ValueError('not a nonempty rectangle')
    labels = defaultdict(list)
    for y,row in enumerate(grid):
        for x,t in enumerate(row):
            labels[t].append((x,y))
    if expected is None:
        expected = inventory(n)
    seen = {}
    for t,s in labels.items():
        if len(s)!=n:
            raise ValueError(f'{t} has {len(s)} cells')
        k = canon(s)
        if k in seen:
            raise ValueError(f'{t} duplicates {seen[k]}')
        seen[k] = t
    if set(expected)!=set(seen):
        raise ValueError(f'{len(set(expected)-seen.keys())} missing shapes, '
                         f'{len(seen.keys()-set(expected))} invalid shapes')
    print(f'OK  {len(grid[0])} x {len(grid)}  {len(seen)} distinct free hole-free {n}-ominoes  {sum(map(len,grid))} cells')
    return len(grid[0]),len(grid)

if __name__=='__main__':
    signal.alarm(90)
    n = int(sys.argv[2]) if len(sys.argv)>2 else 9
    if sys.argv[1]=='--table':
        for i,s in enumerate(inventory(n)):
            for t in sorted(set(orientations(s))):
                print(i,*(a for p in t for a in p))
    else:
        check(sys.argv[1],n)
