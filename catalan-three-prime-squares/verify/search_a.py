"""First search (Proposition 1.1), m <= 10^4. Run with python3 -I -B search_a.py. All bounds and square roots are integral."""
from math import isqrt

limit = 10_000
primes = [p for p in range(5, isqrt(3*limit**2) + 1)
          if all(p % d for d in range(2, isqrt(p) + 1))]
roots = {p*p: p for p in primes}


def triples(m):
    """Yield every representation in nondecreasing order."""
    for i, p in enumerate(primes):
        if p > m:
            break
        remainder = 3*m*m - p*p
        for j in range(i, len(primes)):
            q = primes[j]
            if 2*q*q > remainder:
                break
            r = roots.get(remainder - q*q)
            if r is not None:
                yield p, q, r


checked = diagonal = other = 0
failures = []
for m in range(1, limit + 1, 2):
    if m % 5 == 0:
        continue
    if m <= 21:
        print(m, 3*m*m, list(triples(m)))
    checked += 1
    if m*m in roots:
        diagonal += 1
        continue
    witness = next(triples(m), None)
    if witness is None:
        failures.append(m)
    else:
        assert sum(x*x for x in witness) == 3*m*m
        other += 1

print(f"Limit {limit}, checked {checked}, diagonal {diagonal}, other successes {other}")
print("Failures", failures)
assert failures == [1, 3], failures
print("OK: the only failures up to", limit, "are m = 1, 3")
