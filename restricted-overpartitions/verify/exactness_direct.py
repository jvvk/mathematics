"""Direct test of the exactness prediction: P(4 p^k m - 1) / p^e mod p = coefficient of q^m in (leading row) . e_1.
Counts come from the eta quotient with python-flint; the predicted rows are only for this comparison."""
import sys
if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")
from flint import nmod_poly
from program2 import ROWS, basis, eta_quotient
import numpy as np
def euler(t, n, m):
    c = [0]*n; j = 0
    while t*j*(3*j-1)//2 < n:
        for jj in {j, -j}:
            e = t*jj*(3*jj-1)//2
            if e < n: c[e] = (-1)**j % m
        j += 1
    return nmod_poly(c, m)
def counts(p, r, n, m):
    num, den = nmod_poly([1], m), nmod_poly([1], m)
    for t, e in [(t, e) for t, e in r.items()] + [(p*t, -e) for t, e in r.items()]:
        for _ in range(abs(e)):
            if e > 0: num = (num*euler(t, n, m)).truncate(n) if hasattr(num, 'truncate') else nmod_poly((num*euler(t, n, m)).coeffs()[:n], m)
            else: den = nmod_poly((den*euler(t, n, m)).coeffs()[:n], m)
    return nmod_poly((num*den.inverse_series_trunc(n)).coeffs()[:n], m) if hasattr(den, 'inverse_series_trunc') else series(num, den, n, m)
def series(num, den, n, m):
    inv = nmod_poly([1], m); k = 1
    while k < n:
        k = min(2*k, n); t = nmod_poly((inv*nmod_poly(den.coeffs()[:k], m)).coeffs()[:k], m)
        inv = nmod_poly((inv*(nmod_poly([2], m)-t)).coeffs()[:k], m)
    return nmod_poly((num*inv).coeffs()[:n], m)
rows = {13: {1: [7,8,4], 2: [7,2,9], 3: [0,12,3], 4: [1,6,12]}}
v7 = [3,3,1,1,1,0,0,6,6,2,1,0]; rows[7] = {1: v7, 3: [2*x % 7 for x in v7], 5: [4*x % 7 for x in v7]}
if __name__ == '__main__':
    bad = 0
    for p, (mu, N, b, a, d, r) in ROWS.items():
        for k, u in rows[p].items():
            e = k if p == 13 else 1 + k//2
            n = min(300000, 4*p**k*40); m = p**(e+1)
            c = counts(p, r, n, m); E = basis(p, 1, 60, p)[0]
            ms = [i for i in range(1, 41) if 4*p**k*i - 1 < n]
            got = [int(c[4*p**k*i-1]) for i in ms]
            pred = [sum(u[j]*int(E[j][i]) for j in range(d)) % p for i in ms]
            good = all(g % p**e == 0 for g in got) and [g//p**e % p for g in got] == pred
            bad += not good
            print(f"p={p} k={k}: {len(ms)} values, {'PASS' if good else 'FAIL'}; first residues {pred[:6]}")
    sys.exit(bad > 0)
