"""Executable check of the Extension Lemma and its proof (independent of the C tools).

Lemma. G connected, some path of order m+1 exists, every (m+1)-path has both ends open (an end is open if it has
a neighbour off the path). Then every m-path P is a consecutive subpath of some (m+1)-path.

For every connected graph from geng (orders given on the command line), every m with 2 <= m <= n-1 satisfying the
hypothesis, and every m-path P, this script RUNS THE PROOF: start (an (m+1)-path meeting V(P)), then repeated
slide / grow moves, asserting that every intermediate object is a path of order m+1 and that the common segment
strictly grows, until P itself is consecutive in the path. It also checks the lemma's conclusion directly.
Mutants (--mutant): 'oneend' (hypothesis: some end open) and 'disconnected' (all graphs) must produce failures of
the conclusion; 'norotate' (proof without the rotation move) must get stuck. ('shift', hypothesis at m+2, is an
equivalent mutant: true by iterating the lemma; kept only as a note.)
"""
import sys as _sysO
if _sysO.flags.optimize:
    raise SystemExit("run without -O: the checks use assert")
import argparse, subprocess, sys
_ap = argparse.ArgumentParser(description='Run the proof of the extension lemma on all connected graphs.')
_ap.add_argument('orders', nargs='+', type=int, help='graph orders, each at least 3')
_ap.add_argument('--mutant', choices=['oneend', 'disconnected', 'norotate', 'shift'])
ARGS = _ap.parse_args()
if any(n < 3 for n in ARGS.orders):
    _ap.error('every order must be at least 3')
NOROTATE = ARGS.mutant == 'norotate'

def g6(s):
    n = ord(s[0]) - 63; bits = []
    for ch in s[1:]:
        c = ord(ch) - 63; bits += [(c >> (5 - i)) & 1 for i in range(6)]
    adj = [set() for _ in range(n)]; k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]: adj[i].add(j); adj[j].add(i)
            k += 1
    return n, adj

def paths(n, adj, l):
    out = []
    def rec(p, used):
        if len(p) == l: out.append(tuple(p)); return
        for w in adj[p[-1]]:
            if w not in used: used.add(w); p.append(w); rec(p, used); p.pop(); used.discard(w)
    for s in range(n): rec([s], {s})
    return out

def is_path(adj, q):
    return len(set(q)) == len(q) and all(q[i + 1] in adj[q[i]] for i in range(len(q) - 1))

def open_end(adj, q, e): return bool(adj[e] - set(q))

def segment_in(q, P, lo, hi):
    """is P[lo..hi] consecutive in q (either orientation)? return start index in q or None"""
    seg = list(P[lo:hi + 1]); L = len(seg)
    for s in range(len(q) - L + 1):
        w = list(q[s:s + L])
        if w == seg or w == seg[::-1]: return s
    return None

def slide_to_front(adj, q, P, lo, hi):
    q = list(q)
    while True:
        s = segment_in(q, P, lo, hi); assert s is not None
        if s == 0: return q
        y = next(iter(sorted(adj[q[-1]] - set(q))))       # last vertex is open by hypothesis
        q = q[1:] + [y]; assert is_path(adj, q)

def grow_front(adj, q, P, lo, hi, m):
    """q has the segment P[lo..hi] at its front. Try to grow it by the outward P-neighbour of the front vertex."""
    L = hi - lo + 1
    front = q[0]
    if L == 1: cands = [(lo - 1, lo - 1, hi), (hi + 1, lo, hi + 1)]
    else:
        cands = [(lo - 1, lo - 1, hi)] if front == P[lo] else [(hi + 1, lo, hi + 1)]
    for idx, nlo, nhi in cands:
        if not (0 <= idx < m): continue
        xp = P[idx]
        if xp not in q:
            nq = [xp] + q[:-1]
        else:
            if NOROTATE: continue
            u = q.index(xp)                                  # rotation at the front using edge front - xp
            nq = q[:u][::-1] + q[u:]
        assert is_path(adj, nq) and len(nq) == m + 1, "move produced a non-path"
        assert segment_in(nq, P, nlo, nhi) is not None, "segment did not grow"
        return nq, nlo, nhi
    return None

def run_proof(n, adj, P, m):
    S = set(P)
    Qs = paths(n, adj, m + 1)
    q = Qs[0]                                                # an arbitrary long path, as in Corollary 5
    started = 0
    if not set(q) & S:                                       # start step: build an (m+1)-path meeting S
        q0 = q
        dist = {v: None for v in range(n)}; prev = {}
        frontier = list(q0)
        for v in q0: dist[v] = 0
        while frontier:
            nf = []
            for a in frontier:
                for b in adj[a]:
                    if dist[b] is None: dist[b] = dist[a] + 1; prev[b] = a; nf.append(b)
            frontier = nf
        w = min(S, key=lambda v: dist[v]); chain = [w]
        while chain[-1] not in q0: chain.append(prev[chain[-1]])
        chain = chain[::-1]                                  # q_c, w1, ..., w_d = p_x
        c = q0.index(chain[0]); x = P.index(w)
        tail = list(P[x::-1]) if x + 1 >= m - x else list(P[x:])
        best = max([list(q0[:c + 1]) + chain[1:-1] + tail, list(q0[c:][::-1]) + chain[1:-1] + tail], key=len)
        assert is_path(adj, best) and len(best) >= m + 2
        i = best.index(w); s = max(0, min(i, len(best) - (m + 1)))
        q = best[s:s + m + 1]; assert is_path(adj, q) and set(q) & S
        started = 1
    v = next(v for v in q if v in S); lo = hi = P.index(v)
    while hi - lo + 1 < m:
        grown = False
        for direction in (0, 1):
            qq = slide_to_front(adj, q if direction == 0 else q[::-1], P, lo, hi)
            r = grow_front(adj, qq, P, lo, hi, m)
            if r: q, lo, hi = r; grown = True; break
        assert grown, "proof stuck: segment cannot grow"
    assert segment_in(q, P, 0, m - 1) is not None
    return started

def main():
    orders, mutant = ARGS.orders, ARGS.mutant
    inst = fails = starts = 0
    for N in orders:
        flags = ['-q'] if mutant == 'disconnected' else ['-cq']
        for s in subprocess.run(['geng'] + flags + [str(N)], capture_output=True, text=True, check=True).stdout.split():
            n, adj = g6(s)
            allp = {l: paths(n, adj, l) for l in range(2, n + 1)}
            for m in range(2, n):
                hl = m + 2 if mutant == 'shift' else m + 1
                if hl > n or not allp[hl]: continue
                if mutant == 'oneend': hyp = all(open_end(adj, q, q[0]) or open_end(adj, q, q[-1]) for q in allp[hl])
                else: hyp = all(open_end(adj, q, q[0]) and open_end(adj, q, q[-1]) for q in allp[hl])
                if not hyp: continue
                for P in allp[m]:
                    if P[0] > P[-1]: continue
                    inst += 1
                    ok = open_end(adj, P, P[0]) or open_end(adj, P, P[-1])
                    if not ok:
                        fails += 1
                        if fails <= 2: print('  conclusion fails:', s, 'm=', m, 'P=', P)
                    elif mutant in (None, 'norotate'):
                        starts += run_proof(n, adj, P, m)
    print(f"orders={orders} mutant={mutant} instances={inst} failures={fails} start_steps={starts}")
    if fails:
        sys.exit(1)

main()
