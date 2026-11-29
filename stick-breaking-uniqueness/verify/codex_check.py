"""Independent finite checks by Codex (OpenAI), written from the note alone; shares no code with bet_check.py.
Run: python3 codex_check.py (needs mpmath)

All grid predicates use Fraction and a certified rational enclosure of ln(2).
Floating-point BET checks are supplemental and explicitly labelled.
"""
from fractions import Fraction as F
import sys

if not __debug__:
    sys.exit('run without -O: the checks are assert statements')
import mpmath as mp

# ln(2) = 2 atanh(1/3); bound the omitted positive tail geometrically.
K = 100
LO = 2 * sum((F(1, (2*j+1)*3**(2*j+1)) for j in range(K)), F(0))
HI = LO + F(2, (2*K+1)*3**(2*K+1)) / (1-F(1,9))

def less_than_log(x):
    assert x <= LO or x >= HI, 'increase K'
    return x <= LO

def valid(s, q):
    n = len(s)
    return (s[-1] < 2*s[0]
            and less_than_log(F(q, 2*n*s[0]))
            and not less_than_log(F(q, n*s[-1])))

def grid(q):
    # Sorted states quotient out locations and equal-length permutations only.
    states = {(q,)}
    counts, edges, nonlong, nongreedy = [], 0, 0, 0
    witness = None
    n = 1
    while states:
        counts.append(len(states))
        next_states = set()
        for s in sorted(states):
            for pos, length in enumerate(s):
                if pos and length == s[pos-1]:
                    continue
                rest = s[:pos] + s[pos+1:]
                for a in range(1, length//2+1):
                    b = length-a
                    t = tuple(sorted(rest+(a,b)))
                    if not valid(t,q):
                        continue
                    edges += 1
                    nonlong += length != s[-1] or s.count(length) != 1
                    bad = bool(rest) and b > rest[0]
                    nongreedy += bad
                    if bad and witness is None:
                        witness = (s,(a,b),t)
                    # The other half of Definition 3 follows from strict ratio.
                    assert not rest or 2*a > rest[-1]
                    next_states.add(t)
        states = next_states
        n += 1
    print(f'GRID q={q}: states_by_n={counts}; accepted_edges={edges}; '
          f'non_unique_longest_splits={nonlong}; new_piece_above_old_min={nongreedy}')
    if witness:
        print(f'  first_finite_nongreedy_witness_units={witness}')
    assert nonlong == 0, 'a stick other than the unique longest was split'

def index_tests():
    # Necessary interval for length of a stick alive at N and broken at i.
    # Divide length by c: 1/(2N) < length/c < 1/i.
    cases = failures = weak_boundary = 0
    for N in range(1,101):
        possible = [i for i in range(N,4*N+1) if F(1,2*N)<F(1,i)]
        cases += 3*N+1
        failures += possible != list(range(N,2*N))
        weak_possible = [i for i in range(N,4*N+1) if F(1,2*N)<=F(1,i)]
        assert weak_possible == list(range(N,2*N+1))
        weak_boundary += 2*N in weak_possible
    assert failures == 0, 'index window failure'
    print(f'INDEX: {cases} (N,i) cases; interval_failures={failures}; '
          f'i=2N feasible_if_both_bounds_weak={weak_boundary}')
    frontier={1}
    for N in range(1,10001):
        assert frontier == set(range(N,2*N))
        frontier.remove(N)
        frontier.update((2*N,2*N+1))
    print('TREE: 10000 frontier transitions checked; failures=0')

def boundary_tests():
    assert valid((1,1),2)
    # Any next split leaves the other half intact and creates a piece <=1/4.
    assert F(1,2)/F(1,4)==2
    print('TIE: (1/2,1/2) passes stage 2; every next split has ratio >=2')
    assert valid((35,61),96) and valid((24,35,37),96)
    assert less_than_log(F(24,35))
    print('FINITE WITNESS: (1) -> (35,61)/96 -> (24,35,37)/96 passes (18); '
          'any stage 4 has 4M>=35/24>c, so no real extension')
    assert valid((2,3),5) and F(3,2)**5 < 2**3
    print('LORENZ: (3/5,2/5) passes single-state (18) but 3/5>log2(3/2)')

def numerical_bet():
    mp.mp.dps=80
    c=1/mp.log(2)
    def ell(n):
        return mp.log1p(mp.mpf(1)/n)/mp.log(2)
    for n in range(1,10001):
        M,m=ell(n),ell(2*n-1)
        assert M/m<2 and n*M<c and n*m>c/2
        assert abs(M-ell(2*n)-ell(2*n+1))<mp.mpf('1e-75')
        assert c/(n+1)<M<c/n
    print('BET (80 decimal digits): n=1..10000; (18), recurrence, Lemma 7 failures=0')
    for n in (1,2,3,10):
        print('  n=%d M=%s m=%s rho=%s' %
              (n,mp.nstr(ell(n),18),mp.nstr(ell(2*n-1),18),
               mp.nstr(ell(n)/ell(2*n-1),18)))
    for n in (1,2,10):
        for k in (0,1,4,12):
            d=2**k
            lower=c*sum((F(1,i) for i in range(d*n+1,d*(n+1)+1)),F(0))
            upper=c*sum((F(1,i) for i in range(d*n,d*(n+1))),F(0))
            assert lower<ell(n)<upper
            # Exact identity for the width of the two sums, divided by c.
            assert (sum((F(1,i) for i in range(d*n,d*(n+1))),F(0))
                    -sum((F(1,i) for i in range(d*n+1,d*(n+1)+1)),F(0))
                    ==F(1,d*n*(n+1)))
    print('RIEMANN: n in {1,2,10}, k in {0,1,4,12}; squeeze/width failures=0')
    for n in range(2,10001):
        assert (n-1)*ell(2*n-2)<c/2
        assert abs(ell(2*n-2)+ell(2*n-1)-ell(n-1))<mp.mpf('1e-75')
    print('THEOREM 8 reverse gluing (80 decimal digits): n=2..10000; failures=0')

if __name__=='__main__':
    print('EXACT GRID: ln(2) certified by 100-term rational atanh sum and geometric tail')
    for q in (12,24,48,96,192,384):
        grid(q)
    index_tests()
    boundary_tests()
    numerical_bet()
