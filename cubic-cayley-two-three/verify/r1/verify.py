"""Proof checker for round1.md. Standard library only. Run without -O."""
from itertools import product
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError('Assertions must be enabled')
HERE = Path(__file__).resolve().parent
CUTS = json.loads((HERE / 'cuts.json').read_text())


def components(g):
    unseen = set(g)
    result = []
    while unseen:
        todo = [unseen.pop()]
        part = set(todo)
        while todo:
            u = todo.pop()
            for v in g[u]:
                if v in unseen:
                    unseen.remove(v)
                    part.add(v)
                    todo.append(v)
        result.append(part)
    return result


def tile(w, h, side, p):
    # The only wrap edges belong to the new columns.
    L = 5 if (w,h,side) == (3,3,0) else 4
    k = 4*L
    cells = list(product(range(w), range(h)))
    ports = [[], [(-1,0),(-1,1)], [(0,-1),(1,-1)]][side]
    lines = cells + ports
    cuts = CUTS[f'{w}{h}{side}{p}']
    g = {i:set() for i in range(k*len(lines))}

    def join(u,v):
        assert u != v and v not in g[u]
        g[u].add(v)
        g[v].add(u)

    for u in g:
        i,j = divmod(u,k)
        if j+1 < k:
            join(u,u+1)
        elif i < w*h:
            join(u,i*k)
    loose = set()
    for u in cuts:
        assert 0 <= u < len(g) and u%k != k-1
        assert u not in loose and u+1 not in loose
        g[u].remove(u+1)
        g[u+1].remove(u)
        loose.update([u,u+1])
    while loose:
        u = loose.pop()
        i,j = divmod(u,k)
        x,y = lines[i]
        dx,dy = [(1,0),(0,1),(-1,0),(0,-1)][j%4]
        v = lines.index((x+dx,y+dy))*k + (j ^ 2)
        loose.remove(v)
        join(u,v)

    ends = [lines.index(t)*k+j for t in ports for j in (0,k-1)]
    assert all(len(g[u]) == 2-(u in ends) for u in g)
    parts = components(g)
    if side:
        assert len(parts) == 2
        assert sorted(sorted(i for i,u in enumerate(ends) if u in part)
                      for part in parts) == [[[0,3],[1,2]], [[0,2],[1,3]]][p]
    else:
        assert len(parts) == 1
    return g,lines,k,ends


# Coordinates in twice the (z,c,d) basis
STEP = {(0,1):(0,0,0), (1,2):(0,0,0), (2,3):(0,0,0),
        (3,0):(2,0,0), (0,2):(-1,-1,1), (1,3):(-1,1,1)}
STEP.update({(v,u):tuple(-i for i in t) for (u,v),t in list(STEP.items())})


def reduce_vec(v,m,kind):
    # Reduce first mod 2m. In B flip all high bits to clear the first.
    # In F flip pairs to clear the first and second.
    a,b,c = (t % (2*m) for t in v)
    if kind == 'B' and a >= m:
        return a-m, (b+m)%(2*m), (c+m)%(2*m)
    if kind == 'F':
        return a%m,b%m,(c + (a//m + b//m)*m)%(2*m)
    return a,b,c


def order(m, kind):
    return {'P':8,'B':4,'F':2}[kind]*m**3


def check_walk(m,kind,word):
    assert len(word) == order(m,kind)
    seen = set()
    u,t = 0,(0,0,0)
    for v in map(int,word):
        assert (u,t) not in seen
        seen.add((u,t))
        t = reduce_vec([a+b for a,b in zip(t,STEP[u,v])],m,kind)
        u = v
    assert (u,t) == (0,(0,0,0))


def verify():
    count = 0
    for w,h in product(range(3,6),repeat=2):
        row = []
        for side,p in [(0,0),(1,0),(1,1),(2,0),(2,1)]:
            tile(w,h,side,p)
            row.append(len(CUTS[f'{w}{h}{side}{p}']))
            count += 1
        print('tile',w,h,*row)
    print(count,'tile certificates verified')
    need = {(m,k) for m in range(1,8) for k in 'PBF' if k!='F' or m%2==0}
    for line in (HERE / 'small.txt').read_text().splitlines():
        m,kind,word = line.split()
        m = int(m)
        need.remove((m,kind))
        check_walk(m,kind,word)
        print('cycle',m,kind,len(word))
    assert not need
    print('17 small cycles verified')


if __name__ == '__main__':
    verify()
