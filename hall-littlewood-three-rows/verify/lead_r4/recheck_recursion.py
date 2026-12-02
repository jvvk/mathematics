"""Lead's independent recheck of Codex R4 (codex_route_r4.md), sharing no code with codex_r4/.

Implements only:
  (9)  [Q'_xi] C_m Q'_eta = t^{sum C(eta'_i - xi'_i + 1, 2)} prod_i [eta'_i - xi'_{i+1} + 1 ; eta'_i - xi'_i + 1]_t,
       zero unless xi'_i <= eta'_i + 1 for all i (|xi| = |eta| + m);
  (11) g_0 = 1, g_1 = 0, g_j = t (1+t)^{j-2};
  (12) Q'_{(m,beta)}(t+1) = sum_{i >= 0} prod g_{i_j} C_{m+|i|} Q'_{beta - i}(t+1),  Q'_{(m)} = h_m = Q'_{(m)}(t).
Compares b_{lambda,mu}(t+1,t) with the stored charge-statistic data compute/data/nXX.json (b_t1_t[lambda][mu]).
Polynomials in t are tuples of ints (coefficient lists). Exits 1 on any mismatch or negative coefficient.
Run: python3 -I lead_r4/recheck_recursion.py <data_dir> <max_n>
"""

import json
import sys
from functools import cache
from pathlib import Path

Poly = tuple[int, ...]


def padd(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    r = [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
    while r and r[-1] == 0:
        r.pop()
    return tuple(r)


def pmul(a: Poly, b: Poly) -> Poly:
    if not a or not b:
        return ()
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    while r and r[-1] == 0:
        r.pop()
    return tuple(r)


ONE: Poly = (1,)


def tpow(k: int) -> Poly:
    return (0,) * k + (1,)


@cache
def gauss(n: int, k: int) -> Poly:
    if k < 0 or k > n:
        return ()
    if k == 0 or k == n:
        return ONE
    return padd(gauss(n - 1, k - 1), pmul(tpow(k), gauss(n - 1, k)))


@cache
def g(j: int) -> Poly:
    if j == 0:
        return ONE
    if j == 1:
        return ()
    r: Poly = (0, 1)
    for _ in range(j - 2):
        r = pmul(r, (1, 1))
    return r


def conj(p: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(sum(1 for x in p if x > i) for i in range(p[0])) if p else ()


@cache
def partitions(n: int, mx: int | None = None) -> tuple[tuple[int, ...], ...]:
    if mx is None:
        mx = n
    if n == 0:
        return ((),)
    out = []
    for f in range(min(n, mx), 0, -1):
        for rest in partitions(n - f, f):
            out.append((f,) + rest)
    return tuple(out)


@cache
def ccoef(xi: tuple[int, ...], eta: tuple[int, ...]) -> Poly:
    a, b = conj(eta), conj(xi)
    n = max(len(a), len(b)) + 1
    a = a + (0,) * (n - len(a))
    b = b + (0,) * (n - len(b) + 1)
    r = ONE
    e = 0
    for i in range(n):
        if b[i] > a[i] + 1:
            return ()
        d = a[i] - b[i] + 1
        e += d * (d - 1) // 2
        r = pmul(r, gauss(a[i] - b[i + 1] + 1, d))
        if not r:
            return ()
    return pmul(tpow(e), r)


def C(m: int, vec: dict) -> dict:
    out: dict = {}
    for eta, c in vec.items():
        size = sum(eta) + m
        if size < 0:
            continue
        for xi in partitions(size):
            k = ccoef(xi, eta)
            if k:
                out[xi] = padd(out.get(xi, ()), pmul(c, k))
    return {k: v for k, v in out.items() if v}


@cache
def Qq(a: tuple[int, ...]) -> tuple:
    """Q'_a(t+1) in the Q'(t) basis, via recursion (12). Returned as sorted tuple of (partition, poly)."""
    if len(a) == 0:
        return (((), ONE),)
    if len(a) == 1:
        return (((a[0],), ONE),) if a[0] > 0 else ((((), ONE),) if a[0] == 0 else ())
    m, beta = a[0], a[1:]
    s = sum(beta)
    if s < 0:
        return ()
    total: dict = {}

    def vecs(k: int, budget: int):
        if k == 0:
            yield ()
            return
        for x in [0] + list(range(2, budget + 1)):
            for rest in vecs(k - 1, budget - x):
                yield (x,) + rest

    for i in vecs(len(beta), s):
        w = ONE
        for x in i:
            w = pmul(w, g(x))
        inner = dict(Qq(tuple(bj - ij for bj, ij in zip(beta, i))))
        if not inner:
            continue
        for xi, c in C(m + sum(i), inner).items():
            total[xi] = padd(total.get(xi, ()), pmul(w, c))
    return tuple(sorted((k, v) for k, v in total.items() if v))


def main() -> int:
    data_dir, max_n = Path(sys.argv[1]), int(sys.argv[2])
    checked = bad = neg = 0
    for n in range(1, max_n + 1):
        d = json.loads((data_dir / f"n{n:02d}.json").read_text())
        parts = [tuple(p) for p in d["partitions"]]
        for j, mu in enumerate(parts):
            got = dict(Qq(mu))
            for i, lam in enumerate(parts):
                want = tuple(d["b_t1_t"][i][j])
                while want and want[-1] == 0:
                    want = want[:-1]
                have = got.get(lam, ())
                checked += 1
                if have != want:
                    bad += 1
                    if bad <= 5:
                        print("MISMATCH", lam, mu, have, want)
                if any(c < 0 for c in have):
                    neg += 1
        print(
            f"n={n} pairs so far {checked} mismatches {bad} negatives {neg}", flush=True
        )
    print(f"TOTAL checked={checked} mismatches={bad} negatives={neg}")
    if bad or neg:
        print("RECHECK FAILED")
        print("VALIDATION FAILED")
        return 1
    print("RECHECK PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
