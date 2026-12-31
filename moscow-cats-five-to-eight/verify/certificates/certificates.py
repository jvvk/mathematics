"""Exact verifier. Run with Python 3 in the directory containing the words."""
from pathlib import Path

# filename, k, number of terms, coefficients of P from degree 0 upward
cases = [
    ('k5short.txt', 5, 780,  '+00-0-0-00+'),
    ('k5.txt',      5, 1638, '++0-----0++'),
    ('k6.txt',      6, 5084, '++0-----0++'),
    ('k7.txt',      7, 17200,'+0-0+0-00-00-0+0-0+'),
    ('k8.txt',      8, 8188, '++0-----0+++++0-----0++'),
]
# The digits are labels only (the k8 word starts with 2); the reference part here is digit 0.

def verify(filename, k, N, signs):
    P = [dict(zip('+-0', (1, -1, 0)))[c] for c in signs]
    d = len(P) - 1
    if P[0] != 1 or P[-1] != 1 or sum(P) >= 0:
        raise ValueError('root test failed')
    half = Path(__file__).with_name(filename).read_text().strip()
    word = [int(c) for c in half + half[::-1]]
    if len(word) != N or N <= k or set(word) != set(range(k)):
        raise ValueError('word test failed')
    peak, tail = [], []
    for j in range(1, k):
        # Q[0:d] is zero padding, Q[d+i] is the coefficient at degree i.
        Q = [0] * d
        for i,c in enumerate(word):
            a = int(c == j) - int(c == 0)
            Q.append(a - sum(P[h]*Q[d+i-h] for h in range(1, d+1)))
        peak.append(max(map(abs, Q)))
        tail.append(max(map(abs, Q[-d:])))
    if any(tail):
        raise ValueError((filename, tail))
    print(f'PASS {filename}  k={k}  N={N}  degree={d}')
    print('  part sizes', [word.count(j) for j in range(k)])
    print('  max abs quotient coefficients', peak)
    print('  max abs final d entries', tail)

if __name__ == '__main__':
    for case in cases:
        verify(*case)
