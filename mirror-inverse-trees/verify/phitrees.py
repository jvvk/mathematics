"""Enumerate signed F(G(x))-objects for a phi-tree class F = x + phi(xF), G = -F(-x) = x - phi(xG).
phi is given as {k: c_k}: c_k node types with k slots. Objects are nested tuples:
  atom:            ('a', inner)        inner = the object substituted for the atom (or None for a plain atom)
  node:            ('n', type, k, ((head, tree), ...))  each slot = unit (head atom, subtree)
Used to test candidate sign-reversing involutions (Codex or Claude) independently."""
import sys
from functools import lru_cache
from itertools import product


def compositions(total, parts):
    if parts == 0:
        if total == 0: yield ()
        return
    for first in range(1, total - parts + 2):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest


def make_class(phi, atoms_of_size):
    """atoms_of_size(s) -> list of (atom_object, sign) of size s. Returns trees(n) -> list of (tree, sign)."""
    @lru_cache(None)
    def trees(n, signed_nodes):
        out = [(('a', a), sg) for a, sg in atoms_of_size(n)]
        for k, c in phi.items():
            # node of type t with k units; each unit = head atom (size >= 1) + subtree (size >= 1)
            for sizes in compositions(n, 2 * k):
                heads = [atoms_of_size(sizes[2 * i]) for i in range(k)]
                subs = [trees(sizes[2 * i + 1], signed_nodes) for i in range(k)]
                if any(len(h) == 0 for h in heads) or any(len(s) == 0 for s in subs): continue
                for t in range(c):
                    for hs in product(*heads):
                        for ss in product(*subs):
                            sg = -1 if signed_nodes else 1
                            for _, s1 in hs: sg *= s1
                            for _, s2 in ss: sg *= s2
                            units = tuple((('a', h[0]), s[0]) for h, s in zip(hs, ss))
                            out.append((('n', t, k, units), sg))
        return tuple(out)
    return trees


def plain_atoms(s):
    return [(None, 1)] if s == 1 else []


def fog_objects(phi, N):
    G = make_class(phi, plain_atoms)
    gobj = lambda s: list(G(s, True))          # G-objects of size s with signs
    F = make_class(phi, gobj)
    return {n: F(n, False) for n in range(1, N + 1)}


if __name__ == '__main__':
    tests = {'chains t': {1: 1}, 't+t^2': {1: 1, 2: 1}, '2t': {1: 2}, 'schroeder(trunc)': {1: 1, 2: 2, 3: 6}}
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    for name, phi in tests.items():
        objs = fog_objects(phi, N)
        print(name, [(n, len(objs[n]), sum(s for _, s in objs[n])) for n in range(1, N + 1)], flush=True)
