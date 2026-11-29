"""Ring model of Lemma L. Ring s_0..s_{n-1}; edge i joins s_{i-1}, s_i; o[i]=1 means s_{i-1} -> s_i.
Labels A, N, B. Valid: A has an out-edge, B has an in-edge, no directed path (length >= 0) from an A to a B."""
import sys
from itertools import product


def valid(lab, outs, ins):
    n = len(lab)
    for v in range(n):
        if lab[v] == 'A' and not outs[v]: return False
        if lab[v] == 'B' and not ins[v]: return False
    seen = {v for v in range(n) if lab[v] == 'A'}; st = list(seen)
    while st:
        x = st.pop()
        if lab[x] == 'B': return False
        for y in outs[x]:
            if y not in seen: seen.add(y); st.append(y)
    return True


def ring_graph(o):
    n = len(o); outs = [[] for _ in range(n)]; ins = [[] for _ in range(n)]
    for i in range(n):
        a, b = (i - 1) % n, i
        if not o[i]: a, b = b, a
        outs[a].append(b); ins[b].append(a)
    return outs, ins


def path_graph(o):  # o has n-1 entries, edge i joins s_i, s_{i+1}
    n = len(o) + 1; outs = [[] for _ in range(n)]; ins = [[] for _ in range(n)]
    for i, d in enumerate(o):
        a, b = (i, i + 1) if d else (i + 1, i)
        outs[a].append(b); ins[b].append(a)
    return outs, ins


if __name__ == '__main__':
    N = int(sys.argv[1])
    for n in range(1, N + 1):
        tot = nonN = 0
        for o in product((0, 1), repeat=n - 1):
            outs, ins = path_graph(o)
            for lab in product('ANB', repeat=n):
                if valid(lab, outs, ins):
                    tot += 1; nonN += set(lab) != {'N'}
        print('path', n, tot, nonN)
