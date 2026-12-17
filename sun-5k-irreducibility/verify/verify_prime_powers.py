"""Theorem 1.2, range II (Proposition 5.2 of the paper). Uses verify_prime_intervals.py.
Run with python-flint, from any directory. --quick trusts the six degree lists.
Default mode recomputes the six factorizations, which can take several minutes.
"""
import argparse
from flint import ctx
from verify_prime_intervals import GROUPS, factor_degrees, positive_sums, prime

PRIMES = GROUPS[-1]
FIRST = 56095
LAST = min(PRIMES) - 1


def losses(N, p):
    """Superset of possible losses deg F - deg(F mod p), either factor."""
    m = p // 5
    n = N - m
    a, b, c = (k*p//5 - m for k in (2, 3, 4))
    ell = 5*N//p
    if not (5 < p and m < N < p and 1 <= ell <= 4):
        raise ValueError((p, N))
    choices = {0}
    if ell == 2:
        choices.add(a)
        if n % 2 == 0:
            choices.add(n//2)
    elif ell == 3:
        choices.update((b, a-1, a))
        if n % 3 == 0:
            choices.add(n//3)
    elif ell == 4:
        upper = max(2*a, b)
        choices.add(c)
        choices.update(range(c-upper, a+1))
        choices.update(range(c-a, upper+1))
        if n % 2 == 0:
            choices.add(n//2)
        if n % 4 == 0:
            choices.add(n//4)
    return choices | {n-i for i in choices}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--quick', action='store_true')
    parser.add_argument('--threads', type=int, default=1)
    args = parser.parse_args()
    ctx.threads = args.threads
    masks = {}
    print('Using supplied degree lists.' if args.quick else 'Recomputing degree lists.')
    for p, expected in PRIMES.items():
        if not prime(p) or min(expected) <= 0 or sum(expected) != p//5:
            raise ArithmeticError(p)
        if not args.quick and factor_degrees(p, p//5) != expected:
            raise ArithmeticError(f'Incorrect factor degrees at {p}')
        # Include the constant divisor, as either degree might drop to zero.
        divisors = {0} | positive_sums(expected)
        masks[p] = sum(1 << r for r in divisors)
        print(p, len(divisors), 'distinct degrees including zero', flush=True)
    left = []
    for N in range(FIRST, LAST+1):
        possible = (1 << (N//2+1)) - 2
        for p, mask in masks.items():
            allowed = 0
            for i in losses(N, p):
                allowed |= mask << i
            possible &= allowed
            if not possible:
                break
        Q = 1 << (N.bit_length()-1)
        while possible:
            bit = possible & -possible
            d = bit.bit_length()-1
            if d <= N-Q:
                raise ArithmeticError(f'Unresolved N={N}, d={d}')
            left.append((N, d, N-Q))
            possible ^= bit
    print('Remaining before binary test (N, d, N-Q):', left)
    print('All', LAST-FIRST+1, 'indices from', FIRST, 'through', LAST, 'pass.')


if __name__ == '__main__':
    main()
