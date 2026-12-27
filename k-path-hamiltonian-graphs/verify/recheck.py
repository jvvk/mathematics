"""Independent recheck of Theorem 1 and Corollary 5 (Lemma 4 on connected graphs) by brute force.

Shares no code with lphdp.c or extension_lemma.py. For every graph from geng (nauty) of each order given:
  * all paths (vertex sequences) by depth-first search, and all Hamiltonian cycles;
  * a path lies on a Hamiltonian cycle iff it, or its reverse, is a run of consecutive vertices of one;
  * Theorem 1 (2 <= k <= n-1): k-path Hamiltonian implies (k-1)-path Hamiltonian;   (k = n also checked)
  * Corollary 5 (Lemma 4 on connected graphs): if paths of order m+1 exist and all have both ends open,
    then every path of order m has both ends open (so it extends at either end).
Also checks the number of Hamiltonian graphs against OEIS A003216. Every check asserts.
Usage: python3 recheck.py 3 4 5 6 7 8
"""
import sys as _sysO
if _sysO.flags.optimize:
    raise SystemExit("run without -O: the checks use assert")
import subprocess
import sys

A003216 = {3: 1, 4: 3, 5: 8, 6: 48, 7: 383, 8: 6196, 9: 177083}


def decode(s: str) -> list[set[int]]:
    n = ord(s[0]) - 63
    bits = "".join(format(ord(c) - 63, "06b") for c in s[1:])
    nb = [set() for _ in range(n)]
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx] == "1":
                nb[i].add(j)
                nb[j].add(i)
            idx += 1
    return nb


def all_paths(nb: list[set[int]]) -> dict[int, list[tuple[int, ...]]]:
    """Every path, as a vertex tuple in both directions, grouped by order."""
    by = {}

    def dfs(p: list[int], seen: set[int]) -> None:
        by.setdefault(len(p), []).append(tuple(p))
        for w in nb[p[-1]]:
            if w not in seen:
                p.append(w); seen.add(w)
                dfs(p, seen)
                p.pop(); seen.discard(w)

    for v in range(len(nb)):
        dfs([v], {v})
    return by


def check(n: int) -> tuple[int, int, int]:
    out = subprocess.run(["geng", "-q", str(n)], capture_output=True, text=True, check=True).stdout.split()
    ham_graphs = 0
    cor_cases = 0
    for s in out:
        nb = decode(s)
        P = all_paths(nb)
        cycles = [p for p in P.get(n, []) if p[0] in nb[p[-1]]]
        if _conn(nb):
            for m in range(1, n):
                longp = P.get(m + 1, [])
                if not longp:
                    continue
                if all(nb[q[0]] - set(q) for q in longp):
                    cor_cases += 1
                    for p in P[m]:
                        assert nb[p[0]] - set(p) and nb[p[-1]] - set(p), (s, m, p)
        if not cycles:
            continue
        ham_graphs += 1
        windows = set()
        for c in cycles:  # c already appears in every rotation and both directions
            for k in range(1, n + 1):
                windows.add(c[:k])
        ph = {k: all(p in windows for p in P[k]) for k in range(1, n + 1)}
        assert ph[1]
        for k in range(2, n + 1):
            assert not ph[k] or ph[k - 1], (s, k)
    assert n in A003216, f"no OEIS A003216 value stored for n={n}"
    assert ham_graphs == A003216[n], (n, ham_graphs)
    return len(out), ham_graphs, cor_cases


def _conn(nb: list[set[int]]) -> bool:
    seen, stack = {0}, [0]
    while stack:
        for w in nb[stack.pop()]:
            if w not in seen:
                seen.add(w); stack.append(w)
    return len(seen) == len(nb)


if __name__ == "__main__":
    orders = [int(a) for a in sys.argv[1:]]
    if not orders or any(n < 3 for n in orders):
        sys.exit("usage: recheck.py n [n ...] with every n >= 3 (Hamiltonicity needs n >= 3)")
    for n in orders:
        g, h, c = check(n)
        print(f"n={n}: graphs={g} hamiltonian={h} (A003216 ok) corollary5_instances={c}: Theorem 1 and Corollary 5 hold")
