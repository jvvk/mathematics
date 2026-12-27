"""Checks selected displayed formulas and lemmas of box-search.tex (exact arithmetic; no floats): V, lambda, mu, the footrule identity, the word table.
Run without -O: the checks are assertions."""
import sys as _sysO
if _sysO.flags.optimize:
    raise SystemExit("run without -O: the checks use assert")
import sympy as sp
from fractions import Fraction as Fr
from itertools import combinations
from math import comb

m, a, b = sp.symbols('m a b', positive=True)
C2, C3 = m*(m-1)/2, m*(m-1)*(m-2)/6
e2 = C2*(a**2+b**2) + m**2*a*b
e3 = C3*(a**3+b**3) + m*C2*(a**2*b+a*b**2)
V = e3/e2; c = (m-2)/3
al = (V-c*b)/a; be = (V-c*a)/b
s0 = (2*m-1)/3
lam = 3*(al+be-s0)/(m+1)
mu = (al-(1-lam)*c)/(lam*m+1-lam)
D = (m-1)*(a**2+b**2) + 2*m*a*b
E = (m**2-1)*(a**2+b**2) + 2*(m**2-m+1)*a*b
shown = {  # formulas as printed in box-search.tex
    'V': (m-1)*(a+b)*((m-2)*(a**2+b**2)+2*(m+1)*a*b)/(3*D),
    'alpha': ((m-1)*(m-2)*a**2 + 2*(m**2-1)*a*b + m*(m+1)*b**2)/(3*D),
    'lambda': ((m+1)*(a**2+b**2) + 2*(m-2)*a*b)/((m+1)*D),
    '1-lambda': ((m-2)*(m+1)*(a**2+b**2) + 2*(m**2+2)*a*b)/((m+1)*D),
    'mu': ((m-2)*(m+1)*a**2 + 6*(m**2-m+1)*a*b + (5*m-4)*(m+1)*b**2)/(6*E),
    '1-mu': ((5*m-4)*(m+1)*a**2 + 6*(m**2-m+1)*a*b + (m-2)*(m+1)*b**2)/(6*E),
}
true = {'V': V, 'alpha': al, 'lambda': lam, '1-lambda': 1-lam, 'mu': mu, '1-mu': 1-mu}
for k in shown:
    assert sp.simplify(shown[k]-true[k]) == 0, k
    print('formula', k, 'OK')
# weights reproduce (alpha*, beta*)
pts = [(0, m), (m, 0), (c, c+1), (c+1, c)]
w = [lam*(1-mu), lam*mu, (1-lam)*(1-mu), (1-lam)*mu]
assert sp.simplify(sum(wi*p[0] for wi, p in zip(w, pts)) - al) == 0
assert sp.simplify(sum(wi*p[1] for wi, p in zip(w, pts)) - be) == 0
print('convex combination OK')

def fold(x, l):
    x %= l
    return min(x, l-x)
def is_prime(l):
    return l > 1 and all(l % d for d in range(2, int(l**.5)+1))
# Lemma 8: footrule sum = m(m+1)/3 for every r not in {0,1,-1}, 2m+1 prime; fails for some composite 2m+1
for l in range(5, 400, 2):
    mm = (l-1)//2
    vals = {sum(abs(A-fold(r*A, l)) for A in range(1, mm+1)) for r in range(2, l-1)}
    if is_prime(l):
        assert vals == {Fr(mm*(mm+1), 3)}, l
    else:
        assert len(vals) > 1 or vals != {Fr(mm*(mm+1), 3)}, l
print('Lemma (footrule) OK for primes 5..397; fails for every composite odd l in 9..399')

# word table of Section 2: q_w, p_w on {1..m}
def counts(word):
    q, p = [], []
    for i, ch in enumerate(word):
        if ch == 'P': q.append(word[i+1:].count('Q'))
        else: p.append(word[i+1:].count('P'))
    return q, p
for mm in range(2, 30):
    W = {'A': 'P'*mm+'Q'*mm, 'B': 'Q'*mm+'P'*mm, 'C': 'PQ'*mm, 'D': 'QP'*mm}
    want = {'A': (lambda j: mm, lambda j: 0), 'B': (lambda j: 0, lambda j: mm),
            'C': (lambda j: mm-j+1, lambda j: mm-j), 'D': (lambda j: mm-j, lambda j: mm-j+1)}
    for k, word in W.items():
        assert word.count('P') == mm == word.count('Q')
        q, p = counts(word)
        for j in range(1, mm+1):
            assert q[j-1] == want[k][0](j) and p[j-1] == want[k][1](j), (mm, k, j)
print('word table OK for m = 2..29 (A, B, C, D)')
# E[max of a uniform 2-subset of {1..m}] = 2(m+1)/3
for mm in range(2, 40):
    assert Fr(sum(max(x) for x in combinations(range(1, mm+1), 2)), comb(mm, 2)) == Fr(2*(mm+1), 3)
print('E[max] OK')
