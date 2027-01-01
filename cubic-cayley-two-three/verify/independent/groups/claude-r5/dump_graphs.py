"""Write the three lemma covers of lemma_posa.py as adjacency files for the C++ rotation search."""
import sys, os
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib.util
spec = importlib.util.spec_from_file_location('lp', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lemma_posa.py'))
src = open(spec.origin).read().split("for m,skew in [")[0]       # definitions and the face/det checks only
exec(compile(src, 'lemma_posa_defs', 'exec'))
for m, skew in [(14,(0,0,0,0,0)),(14,(3,-5,1,7,2)),(15,(1,2,3,4,5))]:
    adj = build(m, skew); n = len(adj)
    assert n == 20*m*256 and all(len(set(a)) == 3 for a in adj) and all(x in adj[y] for x in range(n) for y in adj[x])
    fn = f"cover_m{m}_{'_'.join(map(str,skew))}.adj"
    with open(fn, 'w') as f:
        f.write(f"{n}\n"); f.writelines(' '.join(map(str,a))+'\n' for a in adj)
    print(fn, n)
