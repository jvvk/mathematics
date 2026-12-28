"""Checks for "Graphs with the largest sum of cubed degree differences". Standard library only.

  words   every threshold word with 4 <= n <= 15: the degrees, the moment bound, inequality (3), the bound (5), the maximum
  table   the triples (a, b, Y) with 3 <= a+b <= 27: the bound (5) never exceeds g(k), equality only at the split graph
  near    the 5 polynomials of the range 4b <= N have positive coefficients
  middle  the 6 boxes for p(x, y) <= 163/2000, and the lower bound for g(k)
Usage: python3 check.py
"""


class P:
    """Integer polynomial in two variables, as a dictionary {(i, j): coefficient}."""

    def __init__(self, c):
        self.c = {e: v for e, v in c.items() if v}

    def __add__(self, o):
        r = dict(self.c)
        for e, v in lift(o).c.items():
            r[e] = r.get(e, 0) + v
        return P(r)
    __radd__ = __add__

    def __neg__(self):
        return P({e: -v for e, v in self.c.items()})

    def __sub__(self, o):
        return self + (-lift(o))

    def __rsub__(self, o):
        return lift(o) - self

    def __mul__(self, o):
        r = {}
        for e, v in self.c.items():
            for f, w in lift(o).c.items():
                k = (e[0] + f[0], e[1] + f[1])
                r[k] = r.get(k, 0) + v * w
        return P(r)
    __rmul__ = __mul__

    def __pow__(self, n):
        r = lift(1)
        for _ in range(n):
            r = r * self
        return r


def lift(x):
    return x if isinstance(x, P) else P({(0, 0): x})


u, v = P({(1, 0): 1}), P({(0, 1): 1})


def g(n, t):
    return t * (n - t) * (n - 1 - t) ** 3


def positive(p, terms):
    return len(p.c) == terms and min(p.c.values()) > 0


def words(top):
    count = 0
    for n in range(4, top + 1):
        best, hits = g(n, (n + 1) // 5), 0
        for mask in range(1 << (n - 1)):
            s = [mask >> i & 1 for i in range(n - 1)]
            # degrees straight from the definition of the graph
            d = [sum(s)] + [c * (i + 1) + sum(s[i + 1:]) for i, c in enumerate(s)]
            b, a, xs, ys, z, o = sum(s), n - 1 - sum(s), [], [], 0, 0
            for c in s:
                if c:
                    xs.append(z)
                    o += 1
                else:
                    ys.append(o)
                    z += 1
            assert sorted(d) == sorted([b] + [b + x for x in xs] + [b - y for y in ys])
            d.sort()
            J = sum((d[j] - d[i]) ** 3 for i in range(n) for j in range(i + 1, n))
            assert J <= best, (n, s)
            hits += J == best
            count += 1
            if a * b == 0:
                assert J == 0
                continue
            X, Y, X2, Y2 = sum(xs), sum(ys), sum(x * x for x in xs), sum(y * y for y in ys)
            assert X + Y == a * b
            A, B = n * a + 3 * Y - X, n * b + 3 * X - Y
            assert J <= A * X2 + B * Y2
            assert a * Y2 <= Y * Y + b * (a * X - X2)
            assert a * X - X2 >= max(0, Y * (a - Y))
            if a * A >= b * B:
                assert a * J <= bound(a, b, Y)
        assert hits == 2, (n, hits)
    print(f"words:  {count} words for 4 <= n <= {top}, all inequalities hold, two maximisers for each n")


def bound(a, b, Y):
    """a times the right-hand side of (5)."""
    n, X = a + b + 1, a * b - Y
    A, B = n * a + 3 * Y - X, n * b + 3 * X - Y
    return a * a * A * X + B * Y * Y - (a * A - b * B) * max(0, Y * (a - Y))


def table(top):
    count = 0
    for N in range(3, top + 1):
        n, k = N + 1, (N + 2) // 5
        for b in range(1, N):
            a = N - b
            for Y in range(a * b + 1):
                X = a * b - Y
                if a * (n * a + 3 * Y - X) < b * (n * b + 3 * X - Y):
                    continue
                count += 1
                excess = bound(a, b, Y) - a * g(n, k)
                assert excess < 0 or (excess == 0 and Y == 0 and b == k), (a, b, Y)
    print(f"table:  {count} triples with 3 <= a+b <= {top}, equality only at Y = 0, b = k")


def near():
    for r in range(-1, 4):
        l = u + (2 if r == 3 else 1)
        k = 4 * l + (1 - r) + v
        n = 5 * k + r
        b = k + l
        a = n - 1 - b
        q = 4 * (4 * a * a - b * (n + 3 * a)) * (g(n, k) - g(n, b)) - a ** 5 * (5 * b - n) ** 2
        assert positive(q, 33), r
    print("near:   5 polynomials with 33 terms each, all coefficients positive")


def middle():
    # x = (x0 + x1 u)/(1 + u) with denominators cleared; the same for y
    xcut = [(5, 8, 20), (8, 14, 20)]
    ycut = [[(0, 4, 24), (4, 6, 24), (6, 12, 24), (12, 24, 24)], [(0, 13, 24), (13, 24, 24)]]
    boxes = 0
    for (p0, p1, D), row in zip(xcut, ycut):
        for q0, q1, E in row:
            x, X = p0 + p1 * u, D * (1 + u)
            y, Y = q0 + q1 * v, E * (1 + v)
            z = X - x
            p = z ** 3 * x * (Y - y) * (z * Y + 4 * x * y) * Y + z * x * x * y * y * (4 * z * x * (Y - y) + x * x * Y)
            assert positive(163 * X ** 5 * Y ** 3 - 2000 * p, 24), (p0, q0)
            boxes += 1
    for e in range(-2, 3):
        k = 6 + u
        N = 5 * k + e
        # 163/2000 and 27/256 over the common denominator 32000
        q = 32000 * g(N + 1, k) - 2608 * N ** 5 - 3375 * N ** 4
        assert positive(q, 6), e
    print(f"middle: {boxes} boxes with 24 terms each and 5 polynomials for g(k), all coefficients positive")


if __name__ == "__main__":
    words(15)
    table(27)
    near()
    middle()
