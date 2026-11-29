"""Independent check of the involution I on F(G(x))-objects, using our own enumerator (phitrees.py).
Representation (phitrees): outer leaf L(g) = ('a', g); outer node O = ('n', t, k, ((('a', g_i), A_i), ...));
inner G-object: ('a', None) bare atom, or ('n', t, k, ((('a', None), H_i), ...))."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from phitrees import fog_objects
if not __debug__:
    raise SystemExit("FAIL: assertions are required; do not run under python -O")

BARE = ('a', None)
A1 = ('a', BARE)            # the size-1 object a = L(bullet)


def I(obj):
    if obj == A1:
        return obj
    if obj[0] == 'a':                         # rule 2: leaf carrying an inner node
        g = obj[1]; _, t, k, units = g
        return ('n', t, k, tuple((('a', h), A1) for (_, h) in units))
    _, t, k, units = obj
    if all(A == A1 for (_, A) in units):      # rule 3: collapse
        return ('a', ('n', t, k, tuple((BARE, head[1]) for (head, _) in units)))
    j = next(i for i, (_, A) in enumerate(units) if A != A1)   # rule 4
    u = list(units); head, A = u[j]; u[j] = (head, I(A))
    return ('n', t, k, tuple(u))


tests = {'t': {1: 1}, 't+t^2': {1: 1, 2: 1}, '2t': {1: 2}, 'schroeder': {1: 1, 2: 2, 3: 6}}
N = int(sys.argv[1]) if len(sys.argv) > 1 else 7
for name, phi in tests.items():
    objs = fog_objects(phi, N)
    total = 0
    for n in range(1, N + 1):
        signs = dict(objs[n])
        assert len(signs) == len(objs[n])                # objects distinct
        for o, s in objs[n]:
            j = I(o)
            assert j in signs, (name, n, o)              # image is an object of the same size
            assert I(j) == o
            if j == o: assert o == A1 and s == 1
            else: assert signs[j] == -s
            total += 1
    print(name, 'objects', total, 'PASS', flush=True)
