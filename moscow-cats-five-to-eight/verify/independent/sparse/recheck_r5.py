"""Independent recheck of the 110 r5 exclusions (shares no code with certall.py / verifyweights.py).
Reads only the data files allrank and weightsall.jsonl. mpmath at 60 digits; reports the smallest margin.
A floating-point recheck at 60 digits, not an interval certificate: the certificates are verify/sparse's Arb checks.
Usage: python3 recheck_r5.py ../../sparse"""
import json, sys
from mpmath import mp, mpf, mpc, polyroots, fabs, re
import sympy as sp
mp.dps = 60
d = sys.argv[1]
rows = [json.loads(l[l.index('['):]) for l in open(d + '/allrank')]
x = sp.symbols('x')

def first_N(p: list[int], k: int = 9) -> int:
    P = sp.Poly(list(reversed(p)), x)
    s = sp.Poly(0, x)
    for n in range(1, 601):
        s = (s * x + 1).rem(P)
        c = [int(t) for t in s.all_coeffs()]
        g = 0
        for t in c: g = sp.igcd(g, t)
        if g >= k: return n
    return 601

worst = None; n_ok = 0
assert len(rows) == 113, len(rows)
records = [json.loads(l) for l in open(d + '/weightsall.jsonl')]
ids = [r[0] for r in records]
assert len(ids) == len(set(ids)) == 110, (len(ids), len(set(ids)))
assert set(range(1, 114)) - set(ids) == {39, 73, 90}
for i, kind, data in records:
    p = rows[i - 1]
    assert kind == 1 and len(data) == 1
    side, L, I, T, coef = data[0]
    assert L == 1 and I == [0]
    assert sp.Poly(list(reversed(p)), x).is_irreducible and p[0] == p[-1] == 1
    z = polyroots(list(reversed(p)), maxsteps=500, extraprec=200)
    if side == 1: z = [1 / r for r in z]
    roots = sorted([r for r in z if r.imag >= -mpf(10)**-40 and fabs(r) < mpf('0.999')], key=lambda r: fabs(r))
    # drop the conjugate twin of real roots counted twice? real roots have imag ~ 0 once each
    b = [mpc(u, v) for u, v in coef]
    assert len(b) <= len(roots)
    N = first_N(p)
    goal = max(mpf(0), sum(re(bb / (1 - a)) for a, bb in zip(roots, b)))
    goal += sum(fabs(bb / (1 - a)) * fabs(a) ** N for a, bb in zip(roots, b))
    w0 = re(sum(b))
    left = w0
    for h in range(1, T):
        w = re(sum(bb * a ** h for a, bb in zip(roots, b)))
        left += min(mpf(0), w)
    left -= sum(fabs(bb) * fabs(a) ** T / (1 - fabs(a)) for a, bb in zip(roots, b))
    margin = left - goal / 9
    assert margin > mpf(10) ** -20, (i, margin)
    n_ok += 1
    if worst is None or margin < worst[1]: worst = (i, margin)
print('excluded for every k >= 9:', n_ok, 'smallest margin', worst[0], mp.nstr(worst[1], 8))
assert n_ok == 110
print('unresolved:', sorted(set(range(1, 114)) - set(ids)))
