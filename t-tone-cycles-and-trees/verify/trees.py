"""Section 3 of the paper, tested from the definitions. Standard library only.

    python3 -I trees.py             packings on v = 5, ..., 19 points, trees for v <= 11
For each v one maximum packing is built. Lemma 3.2 is tested for up to 150 of its triples A. For v <= 11 all vertices
within distance 3 of a root are coloured and every pair at distance at most 3 is compared.
Exit code 0 only if every check passes. No proof depends on this program.
"""
import random
import sys
from itertools import combinations

random.seed(1)


def need(ok, message):
    if not ok:
        sys.exit("FAILED: " + message)


def size(v):
    """Largest packing of triples on v points (Brouwer, Shearer, Sloane and Smith 1990, Theorem 4)."""
    return v * ((v - 1) // 2) // 3 - (v % 6 == 5)


def packing(v):
    """A maximum packing by random exchanges (hill climbing)."""
    blocks, used = set(), {}
    while len(blocks) < size(v):
        x = random.randrange(v)
        free = [y for y in range(v) if y != x and frozenset((x, y)) not in used]
        if len(free) < 2:
            continue
        y, z = random.sample(free, 2)
        old = used.get(frozenset((y, z)))
        if old:
            blocks.remove(old)
            for q in combinations(old, 2):
                del used[frozenset(q)]
        b = frozenset((x, y, z))
        blocks.add(b)
        for q in combinations(b, 2):
            used[frozenset(q)] = b
    return blocks


def is_packing(P, B):
    return all(len(T) == 3 and not T & B for T in P) and all(len(S & T) <= 1 for S, T in combinations(P, 2))


def image(s, T):
    return frozenset(s[c] for c in T)


def disjoint_copy(P, A, B, colours):
    """Lemma 3.2: s exchanges A and B and maps no triple of P into P."""
    s = {**dict(zip(sorted(A), sorted(B))), **dict(zip(sorted(B), sorted(A)))}
    W = [c for c in colours if c not in A | B]
    s.update(zip(W, random.sample(W, len(W))))
    clashes = lambda: {T for T in P if image(s, T) in P}
    C = clashes()
    while C:
        T = min(C, key=sorted)
        for x in T:
            touched = any(x in S and S & A for S in P)
            good = False
            for p in W:
                if p in T:
                    continue
                s[x], s[p] = s[p], s[x]
                D = clashes()
                if D < C:
                    good = True
                    break
                s[x], s[p] = s[p], s[x]
            need(good or not touched, "a touched colour has a good partner")
            if good:
                C = D
                break
        else:
            need(False, "one colour of a clash is touched")
    need(image(s, A) == B and image(s, B) == A, "A and B exchanged")
    need(not any(image(s, T) in P for T in P), "no clash left")
    return {image(s, T) for T in P}


def tree(P, B, colours):
    """Colour everything within distance 3 of a root coloured B; compare all pairs at distance at most 3."""
    col, adj, frontier = [B], [[]], [(0, P, None)]
    for depth in range(3):
        new = []
        for u, Pu, parent in frontier:
            for T in Pu - {parent}:
                col.append(T)
                adj[u].append(len(col) - 1)
                adj.append([u])
                if depth < 2:
                    new.append((len(col) - 1, disjoint_copy(Pu, T, col[u], colours), col[u]))
        frontier = new
    pairs = 0
    for u in range(len(col)):
        ring = [(u, -1)]
        for d in (1, 2, 3):
            ring = [(w, x) for x, y in ring for w in adj[x] if w != y]
            for w, _ in ring:
                pairs += 1
                need(len(col[u] & col[w]) < d, "tree colouring")
    return len(col), pairs


if __name__ == "__main__":
    for v in range(5, 20):
        colours, B = range(v + 3), frozenset(range(v, v + 3))
        P = packing(v)
        need(is_packing(P, B), "packing")
        sample = sorted(P, key=sorted)[:150]
        for A in sample:
            need(is_packing(disjoint_copy(P, A, B, colours), A), "moved packing")
        line = f"v = {v}: {len(P)} triples, Lemma 3.2 for {len(sample)} of them"
        if v <= 11:
            line += "; tree with %d vertices, %d ordered pairs compared" % tree(P, B, colours)
        else:
            line += "; no tree test"
        print(line, flush=True)
