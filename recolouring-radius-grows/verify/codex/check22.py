"""Direct BFS checks on the 22-vertex example. Only the Python standard library."""
from collections import Counter, deque
if not __debug__: raise RuntimeError("Run without -O")  # release edit (Claude, 2026-12-31)

m = 10
n = 2*m
a, b = n, n+1
adj = [[] for _ in range(n+2)]
for i in range(n):
    for j in ([b if i%2 == 0 else a] + ([i-1] if i else [])):
        adj[i].append(j)
        adj[j].append(i)

def count(colours=()):
    i = len(colours)
    if i == len(adj):
        return 1
    excluded = {colours[j] for j in adj[i] if j<i}
    return sum(count(colours+(c,)) for c in range(3) if c not in excluded)

def bfs(start, vertices, stop):
    seen = {start}
    q = deque([(start, 0)])
    layers = Counter()
    while q:
        x, d = q.popleft()
        layers[d] += 1
        if stop(x):
            return d, x, layers
        for i in vertices:
            excluded = {x[j] for j in adj[i]}
            excluded.add(x[i])
            for c in range(3):
                if c in excluded:
                    continue
                y = x[:i] + bytes([c]) + x[i+1:]
                if y not in seen:
                    seen.add(y)
                    q.append((y,d+1))
    return None, None, layers

total = count()
print('Number of proper 3-colourings:', total, flush=True)
_, _, layers = bfs(bytes(i%2 for i in range(n+2)), range(n+2), lambda x:False)
print('C3 layers from the bipartition colouring:', list(layers.values()))
print('Visited:', sum(layers.values()), 'Eccentricity:', max(layers), flush=True)
assert sum(layers.values()) == total == 106272 and max(layers) == 33  # count pinned at release (Claude)

# Fix both extra vertices at colour 3. All path moves use 0,1,2.
# Stop when a new colour is available for a or b.
def can_change(x):
    return any(len({x[i] for i in adj[j]}) < 3 for j in (a,b))
start = bytes(i%3 for i in range(n)) + bytes([3,3])
d, x, layers = bfs(start, range(n), can_change)
print('First possible change of an extra vertex after', d, 'path moves')
print('First exit colouring (path, then a,b):', ''.join(map(str,x)))
print('Complete layers before that distance:', [layers[i] for i in range(d)])
assert d == 36
