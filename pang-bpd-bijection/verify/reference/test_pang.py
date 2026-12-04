"""Pang Conj 5.2.3: psi is a bijection BPD^fpf(z) -> FD(z)."""
import sys, time, traceback
from collections import defaultdict, Counter
from gh import asm_to_pipes, perm_of, psi, compatible_sequences, cs_to_crosses
from symasm import sym_asms
from fd import all_FD

def is_fpf(w): return all(w[w[i]-1] == i+1 and w[i] != i+1 for i in range(len(w)))
n, rmode = int(sys.argv[1]), sys.argv[2]
t = time.time()
by = defaultdict(list)
for A in sym_asms(n):
    P = asm_to_pipes(A)
    if P is not None and is_fpf(perm_of(P)):
        by[perm_of(P)].append(P)
stats = Counter()
ALLFD = all_FD(n)
assert set(ALLFD) == set(by), 'fpf sets differ'
for z, L in sorted(by.items()):
    FD = ALLFD[z]
    imgs = []
    for P in L:
        try:
            out, last = psi(P, n, rmode)
            imgs.append(frozenset((a - r + 1, r) for a, r in out))
        except AssertionError as e:
            stats['assert:' + str(e)[:60]] += 1
            imgs.append(None)
    good = sum(1 for S in imgs if S in FD)
    stats['B'] += len(L); stats['inFD'] += good
    if len(L) != len(FD): stats['count_mismatch'] += 1
    if good == len(L) and len(set(imgs)) == len(L) == len(FD): stats['z_ok'] += 1
    else: stats['z_bad'] += 1
print(n, rmode, dict(stats), f'{time.time()-t:.1f}s')
if stats['z_bad'] or stats['count_mismatch'] or any(k.startswith('assert:') for k in stats):
    sys.exit(1)
