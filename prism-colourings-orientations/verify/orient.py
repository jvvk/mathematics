"""Brute-force acyclic orientations of the prism C_n x K_2 and the square/winding split.

Edges: rung r_i (u_i v_i), top t_i (u_i u_{i+1}), bottom b_i (v_i v_{i+1}), indices mod n.
Bits: r_i = 1 means v_i -> u_i (U); t_i = 1 means u_i -> u_{i+1} (F); b_i = 1 means v_i -> v_{i+1} (F).
"""
import sys
from itertools import product


if not __debug__:
    raise SystemExit("FAIL: assertions are required; do not run under python -O")

def arcs(n, r, t, b):
    A = []
    for i in range(n):
        j = (i + 1) % n
        A.append((n + i, i) if r[i] else (i, n + i))
        A.append((i, j) if t[i] else (j, i))
        A.append((n + i, n + j) if b[i] else (n + j, n + i))
    return A


def acyclic(n, A):
    indeg = [0] * (2 * n)
    out = [[] for _ in range(2 * n)]
    for x, y in A:
        out[x].append(y); indeg[y] += 1
    st = [v for v in range(2 * n) if indeg[v] == 0]; seen = 0
    while st:
        v = st.pop(); seen += 1
        for w in out[v]:
            indeg[w] -= 1
            if indeg[w] == 0: st.append(w)
    return seen == 2 * n


def square_directed(n, r, t, b, i):
    j = (i + 1) % n
    # (U, top F, bottom B, D) or (D, top B, bottom F, U)
    return (r[i] and t[i] and not b[i] and not r[j]) or (not r[i] and not t[i] and b[i] and r[j])


def main(N):
    for n in range(3, N + 1):
        tot = nosq = 0
        for bits in product((0, 1), repeat=3 * n):
            r, t, b = bits[:n], bits[n:2 * n], bits[2 * n:]
            ac = acyclic(n, arcs(n, r, t, b))
            ns = not any(square_directed(n, r, t, b, i) for i in range(n))
            tot += ac; nosq += ns
            assert not (ac and not ns)
        f = 7**n - 2 * 4**n - 2**(n + 1) + 5
        print(n, tot, f, nosq, 7**n + 1, nosq - tot, 2 * 4**n + 2**(n + 1) - 4)
        assert tot == f and nosq == 7**n + 1


if __name__ == "__main__": main(int(sys.argv[1]) if len(sys.argv) > 1 else 6)
