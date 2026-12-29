"""Run with python3 -B check.py. Only the first check needs NumPy."""
from fractions import Fraction as Q
from itertools import product


def small_cases():
    import numpy as np
    rng = np.random.default_rng(5097561)

    def sphere(n):
        v = rng.normal(size=(n, 3))
        return v / np.linalg.norm(v, axis=1)[:, None]

    # The origin is P_B. The two centers in these coordinates are
    # (s,0,0) and (0,t,0). The last three cases vary the original geometry.
    for s, t in [(2**.5, 2**.5), (1.8, .6), (.2, .3), (3, 5)]:
        x = sphere(8) + [s, 0, 0]
        y = sphere(8) + [0, t, 0]
        pairs = []
        for X, Y in [(x, y), (x * [1, -1, -1], y * [-1, 1, 1])]:
            n = np.cross(X, Y)
            pairs.append(''.join(map(str, (n[:, 0] * n[:, 1] < 0).astype(int))))
        print(f'{s:.6g} {t:.6g}  ' + '  '.join(pairs))


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def scale(k, x):
    return tuple(k*a for a in x)


def sub(x, y):
    return add(x, scale(-1, y))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def det(x, y, z):
    return sum(x[i]*(y[i-2]*z[i-1]-y[i-1]*z[i-2]) for i in range(3))


def unit(i, j):
    d = 1+i*i+j*j
    return (Q(2*i, d), Q(2*j, d), Q(2-d, d))


def exact_cases():
    A, C = (-1, 0, 0), (1, 0, 0)
    grid = [unit(i, j) for i, j in product(range(-1, 2), repeat=2)]
    counts = dict(total=0, degenerate_or_endpoint=0, complementary=0,
                  finite_nonzero_reciprocals=0)
    for b in grid:
        if b in (A, C):
            continue
        u, v = sub(A, b), sub(C, b)
        assert dot(u, v) == 0

        def reflect(w):
            return sub(w, scale(2*dot(w, u)/dot(u, u), u))

        for a, c in product(grid, repeat=2):
            counts['total'] += 1
            x, y = sub(add(A, a), b), sub(add(C, c), b)
            X, Y = scale(-1, reflect(x)), reflect(y)
            assert dot(sub(X, u), sub(X, u)) == dot(sub(Y, v), sub(Y, v)) == 1
            assert scale(-1, reflect(X)) == x and reflect(Y) == y
            f, g = det(x, y, u), det(x, y, v)
            F, G = det(X, Y, u), det(X, Y, v)
            assert (F, G) == (-f, g)
            if f*g == 0:
                counts['degenerate_or_endpoint'] += 1
                continue
            assert (f*g < 0) != (F*G < 0)
            counts['complementary'] += 1
            if f != g and f != -g:
                assert ((f+g)/(f-g))*((F+G)/(F-G)) == 1
                counts['finite_nonzero_reciprocals'] += 1
    print(counts)


if __name__ == '__main__':
    small_cases()
    exact_cases()
