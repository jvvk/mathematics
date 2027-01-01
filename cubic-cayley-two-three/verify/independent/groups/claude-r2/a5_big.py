"""Larger Theorem B instances A5 x L_q (q = 5, 7): the q = 7 case has w = m = 7, the single-tile branch of the assembly."""
import sys, os, random
if not __debug__:
    raise RuntimeError('Assertions must be enabled: run without -O')

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a5_sat import run, product, comp_perm, comp_L, A5
for q in (5,7):
    run(f'A5 x L_{q} (ord {360*q*q})', product(comp_perm(A5), comp_L(q,2)), 'random', 2, random.Random(q))
