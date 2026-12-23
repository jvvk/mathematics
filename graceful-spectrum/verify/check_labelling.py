"""Check the intended labelling of the graph G (Section 2 of the paper).

For random finite sets S it builds a core, attaches the triangle and the T pendant edges at x0,
and tests the intended labelling for k = 1..T. If no two labels agree, every difference is recomputed
from the labels. For k = T+1..T+3 only the triangle inequality 2k+3 > k+T+3 is checked.
It does not test rigidity. Failures raise SystemExit, so `python -O` changes nothing."""
import random

def fail(msg): raise SystemExit("FAIL: " + msg)

def build(S, N, rho, L, rng):
    """Return (T, m, vertices, edges, x0); vertices are ('x',i), ('y',i), ('t',1|2), ('p',n)."""
    T = max(S | {1}); m = 2*N - 1
    for _ in range(200):
        ends = set(range(L)) | set(range(N-L, N))
        A = {i for i in range(N) if rng.random() < rho} | ends
        B = ({i for i in range(N) if rng.random() < rho} | ends) - set(range(1, T+1))
        gaps = [a for a in A if a+2*T+3 < N and not any(a+n in A for n in range(1, 2*T+4))]
        if not gaps: continue
        X = A | {N+t-1 for t in range(1, T+2) if t not in S}; Y = {N+j for j in B}
        P = {d: [x for x in X if x+d in Y] for d in range(1, m+1)}
        if all(P.values()): break
    else: fail("no vertex sets found")
    E = [(('x', x), ('y', x+d)) for d in P if not 2 <= d <= T+4 for x in [rng.choice(P[d])]]
    x0 = ('x', rng.choice(gaps))
    E += [(x0, ('t', 1)), (x0, ('t', 2)), (('t', 1), ('t', 2))] + [(x0, ('p', n)) for n in range(T)]
    V = [('x', x) for x in X] + [('y', y) for y in Y] + [('t', 1), ('t', 2)] + [('p', n) for n in range(T)]
    if len(E) != m or len(set(E)) != m: fail("edge count")
    return T, m, V, E, x0

def intended(k, T, V, x0):
    a = x0[1]; rest = [l for l in range(k+1, k+T+4) if l not in (k+1, k+2, 2*k+3)]
    f = {}
    for v in V:
        c, i = v
        if c == 'x': f[v] = i
        elif c == 'y': f[v] = i+k-1
        elif c == 't': f[v] = a + (k+1 if i == 1 else 2*k+3)
        else: f[v] = a + rest[i]
    return f

def verdict(f, k, m, E):
    """'ok', or the first defect found, from the definition of a k-graceful labelling only."""
    if len(set(f.values())) < len(f): return 'collision'
    if min(f.values()) < 0 or max(f.values()) > k+m-1: return 'range'
    if sorted(abs(f[u]-f[v]) for u, v in E) != list(range(k, k+m)): return 'differences'
    return 'ok'

def connected(V, E):
    nb = {v: [] for v in V}
    for u, v in E: nb[u].append(v); nb[v].append(u)
    seen = {V[0]}; todo = [V[0]]
    while todo:
        for w in nb[todo.pop()]:
            if w not in seen: seen.add(w); todo.append(w)
    return len(seen) == len(V)

def main():
    rng = random.Random(22); seen = set(); count = {}; conn = caught = 0
    while len(seen) < 40:
        T = rng.randint(1, 12); S = frozenset(t for t in range(1, T+1) if rng.random() < .5)
        if S in seen: continue
        seen.add(S)
        T, m, V, E, x0 = build(S, rng.randint(1500, 2500), .1, 100, rng); conn += connected(V, E)
        for k in range(1, T+4):
            v = verdict(intended(k, T, V, x0), k, m, E) if k <= T else 'triangle' if 2*k+3 > k+T+3 else fail("bound")
            if (v == 'ok') != (k in S): fail(f"S={sorted(S)} k={k}: {v}")
            if k <= T and k not in S and v != 'collision': fail("wrong reason")
            count[v] = count.get(v, 0)+1
            if v == 'ok':                      # planted errors must be rejected
                f = intended(k, T, V, x0); u = x0; w = rng.choice([v for v in V if v[0] == 'x' and v != x0]); f[u], f[w] = f[w], f[u]
                g = intended(k, T, V, x0); g[('t', 2)] += 1
                h = verdict(f, k, m, E), verdict(g, k, m, E), verdict(intended(k, T, V, x0), k+1, m, E)
                if 'ok' in h: fail(f"planted error accepted {h}")
                caught += 3
    print(f"{len(seen)} distinct sets; {count}; connected {conn}/{len(seen)}; planted errors rejected {caught}/{caught}")
main()
