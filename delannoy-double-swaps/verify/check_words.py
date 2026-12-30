"""Test explicit words for all disjoint offsets through m=100, without group enumeration."""
from math import gcd

if not __debug__:
    raise SystemExit("run without -O: the checks are assert statements")


def test_word(m, p, d):
    identity = tuple(range(m))

    def swap(state, i):
        a = list(state)
        i %= m
        j = (i+1) % m
        a[i], a[j] = a[j], a[i]
        return tuple(a)

    k = next(t for t in range(1, m) if t*p % m == d)

    def chain(state, i):
        for t in range(k):
            j = i + t*p
            state = swap(swap(state, j), j+p)
        return state

    assert chain(identity, 0) == swap(swap(identity, 0), d)
    if d > 1:
        state = identity
        for _ in range(2):
            state = chain(chain(state, 0), d+1)
        assert state == swap(swap(identity, d+1), d)


if __name__ == '__main__':
    counts = dict(coprime=0, square=0, opposite=0, six_point=0)
    for m in range(4, 101):
        for p in range(2, m-1):
            d = gcd(m, p)
            if 2*d == m:
                counts['opposite'] += 1
            elif (m, d) == (6, 2):
                counts['six_point'] += 1
            else:
                test_word(m, p, d)
                counts['coprime' if d == 1 else 'square'] += 1
    print(counts)
