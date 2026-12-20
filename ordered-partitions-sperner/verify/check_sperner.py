"""Python 3, standard library only. Run python3 check_sperner.py.

Only the 22 small cases in small_bounds() enter the proof. The other tests
are independent checks of identities and of the full construction at small n.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial


def require(ok):
    if not ok:
        raise ArithmeticError("verification failed")


def r(a, b):
    return F(1, comb(a + b, a))


def small_bounds():
    worst = (F(0), 0)
    for h in range(3, 25):
        n = (104 * (h - 1)) // 29 + 3
        L = F(n - 1, 2 * h) - F(5, 6)
        z = 1 + F(1, h)
        c0 = L + F(5, 6 * h)

        s = z / (1 + F(2*(h-1), 9*h) / L)
        require(L >= F(2,3) and 2*L >= s)

        def side(a, b):
            return max((r(a, d) - r(a + b, d)) / (L + s * r(a, d))
                       for d in range(1, h + 2))

        q = max(side(a, b) + side(b, a)
                for a in range(1, h + 1) for b in range(1, h + 2 - a))
        test = q * (1 + z * (1 + 1 / (2 * c0)))
        require(test < 1)
        worst = max(worst, (test, h))
        print(f"h={h} n0={n} L={L} c0={c0} q={q} test={test}")


    print('Worst test and h:', worst)


def check_identity():
    # Compare every coefficient of f, including the constant term.
    for h in range(2, 13):
        T = frozenset(range(h))
        j = h
        for pair in [None, *combinations(range(h+1), 2)]:
            target = None if pair is None else (T | {j}) - set(pair)

            def g(row, u):
                return 1 + h * (row - {u} == target) - sum(
                    row - {v} == target for v in row)

            for u in T:
                U = T - {u}
                x = g(U | {j}, j)
                lhs = h*x - sum(g(T - {v} | {j}, j) for v in T)
                rhs = h*g(T, u) - x - sum(g(T - {i} | {j}, u) for i in U)
                require(lhs == rhs)
    print("Local identity verified on all basis vectors for h=2..12.")


def shape_weight(n, S):
    cuts = [0, *sorted(set(range(1, n)) - S), n]
    w = F(1)
    for a, b in zip(cuts, cuts[1:]):
        w /= factorial(b-a)
    return w


def solve(A):
    # Exact Gaussian elimination with a single augmented column.
    for j in range(len(A)):
        p = next(i for i in range(j, len(A)) if A[i][j])
        A[p], A[j] = A[j], A[p]
        pivot = A[j][j]
        A[j] = [x / pivot for x in A[j]]
        for i, row in enumerate(A):
            if i != j and row[j]:
                A[i] = [x - row[j]*y for x, y in zip(row, A[j])]
    return [row[-1] for row in A]


def check_flow(n, h, t):
    # Build the equations from factorial weights, independently of local bounds.
    ground = range(1, n)
    cols = list(map(frozenset, combinations(ground, h-1)))
    rows = list(map(frozenset, combinations(ground, h)))
    weights = {S: shape_weight(n, S) for S in rows + cols}
    idx = {U: i for i, U in enumerate(cols)}
    adj = {T: [T - {i} for i in T] for T in rows}
    N = len(cols)
    A = [[F(0)]*(N+2) for _ in range(N)]
    for T in rows:
        for U in adj[T]:
            row = A[idx[U]]
            rate = (1-t)/2 + t*weights[T]/weights[U]
            row[-1] -= rate
            row[idx[U]] += h*rate
            for V in adj[T]:
                row[idx[V]] -= rate
    for row in A:
        row[-2] = F(-1)
    A.append([F(1)] + [F(0)]*(N+1))
    result = solve(A)
    C = result[-1]
    f = dict(zip(cols, result))
    totals = dict.fromkeys(cols, F(0))
    for T in rows:
        g = {U: 1 + h*f[U] - sum(f[V] for V in adj[T]) for U in adj[T]}
        require(sum(g.values()) == h and min(g.values()) > 0)
        for U in adj[T]:
            totals[U] += g[U] * ((1-t)/2 + t*weights[T]/weights[U])
    require(set(totals.values()) == {C})
    if t == 1:
        require(C == h*sum(weights[T] for T in rows)/sum(weights[U] for U in cols))


if __name__ == "__main__":
    small_bounds()
    check_identity()
    for n, h in [(7, 2), (10, 3), (11, 3), (12, 3), (13, 3)]:
        for t in [F(0), F(1, 2), F(1)]:
            check_flow(n, h, t)
    print("15 exact linear systems passed positivity and both marginal checks.")
