"""Core library: partitions, SSYT, Lascoux-Schutzenberger charge, Kostka-Foulkes K(t),
and the transition matrix b(q,t) = K(t)^{-1} K(q) of BDHT arXiv 2610.41155.

Conventions (checked against the paper, see validate.py):
  s_lambda = sum_mu K_{lambda,mu}(t) P_mu(t),  K_{lambda,mu} = 0 unless mu <= lambda (dominance).
  P_lambda(t) = sum_mu b_{lambda,mu}(q,t) P_mu(q),  b = K(t)^{-1} K(q)  (row index lambda).
Partitions of n are listed in reverse-lex order, a linear extension of dominance (largest first),
so K and b are upper unitriangular.
"""

from __future__ import annotations

from collections.abc import Iterator
from functools import cache

import flint

Partition = tuple[int, ...]
Tableau = tuple[tuple[int, ...], ...]
Cell = tuple[int, int]  # (row, col), 0-based

CTX = flint.fmpz_mpoly_ctx.get(("q", "t"))
Q, T = CTX.gens()
X = flint.fmpz_poly([0, 1])  # univariate variable t
ONE = flint.fmpz_poly([1])
ZERO = flint.fmpz_poly([])


# ---------------------------------------------------------------- partitions
@cache
def partitions(n: int, maxpart: int | None = None) -> tuple[Partition, ...]:
    """All partitions of n in reverse-lex order (largest first)."""
    if maxpart is None:
        maxpart = n
    if n == 0:
        return ((),)
    out: list[Partition] = []
    for first in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - first, first):
            out.append((first,) + rest)
    return tuple(out)


def conjugate(lam: Partition) -> Partition:
    if not lam:
        return ()
    return tuple(sum(1 for p in lam if p > j) for j in range(lam[0]))


def dominates(lam: Partition, mu: Partition) -> bool:
    """lam >= mu in dominance order (same size assumed)."""
    a = b = 0
    for i in range(max(len(lam), len(mu))):
        a += lam[i] if i < len(lam) else 0
        b += mu[i] if i < len(mu) else 0
        if a < b:
            return False
    return True


def n_stat(lam: Partition) -> int:
    return sum(i * p for i, p in enumerate(lam))


def is_hook(lam: Partition) -> bool:
    return len(lam) <= 1 or lam[1] <= 1


# ---------------------------------------------------------------- SSYT
def _hstrips(shape: list[int], k: int) -> Iterator[list[int]]:
    """All shapes nu containing `shape` with nu/shape a horizontal strip of size k."""
    rows = len(shape)
    caps = []
    for j in range(rows + 1):
        cur = shape[j] if j < rows else 0
        cap = (shape[j - 1] if j >= 1 else cur + k) - cur
        caps.append(cap)

    def rec(j: int, left: int, acc: list[int]) -> Iterator[list[int]]:
        if j == rows + 1:
            if left == 0:
                yield acc
            return
        for a in range(min(caps[j], left), -1, -1):
            yield from rec(j + 1, left - a, acc + [a])

    for adds in rec(0, k, []):
        yield adds


def ssyt_content(mu: Partition) -> Iterator[Tableau]:
    """All semistandard tableaux (any shape) with content mu."""

    def rec(i: int, rows: list[list[int]]) -> Iterator[Tableau]:
        if i == len(mu):
            yield tuple(tuple(r) for r in rows)
            return
        shape = [len(r) for r in rows]
        for adds in _hstrips(shape, mu[i]):
            new = [list(r) for r in rows]
            for j, a in enumerate(adds):
                if a:
                    if j == len(new):
                        new.append([])
                    new[j].extend([i + 1] * a)
            yield from rec(i + 1, new)

    yield from rec(0, [])


def shape_of(tab: Tableau) -> Partition:
    return tuple(len(r) for r in tab)


# ---------------------------------------------------------------- charge
def charge_cells(tab: Tableau) -> dict[Cell, int]:
    """Per-box charge index ch_T(x) (Lascoux-Schutzenberger), so ch(T) = sum of values.

    Reading word: rows bottom to top, each left to right. Standard subwords are extracted by
    scanning right-to-left cyclically for 1,2,3,...; the index rises by one each time the
    letter k+1 lies to the right of k (i.e. the scan wraps around).
    """
    word: list[tuple[int, Cell]] = []
    for r in range(len(tab) - 1, -1, -1):
        for c, v in enumerate(tab[r]):
            word.append((v, (r, c)))
    alive = [True] * len(word)
    left = len(word)
    out: dict[Cell, int] = {}
    L = len(word)
    while left:
        # find rightmost 1
        pos = next(p for p in range(L - 1, -1, -1) if alive[p] and word[p][0] == 1)
        idx = 0
        alive[pos] = False
        left -= 1
        out[word[pos][1]] = 0
        k = 1
        while True:
            k += 1
            found = -1
            wrapped = False
            for p in range(pos - 1, -1, -1):
                if alive[p] and word[p][0] == k:
                    found = p
                    break
            if found < 0:
                for p in range(L - 1, pos, -1):
                    if alive[p] and word[p][0] == k:
                        found = p
                        wrapped = True
                        break
            if found < 0:
                break
            if wrapped:
                idx += 1
            alive[found] = False
            left -= 1
            out[word[found][1]] = idx
            pos = found
    return out


def charge(tab: Tableau) -> int:
    return sum(charge_cells(tab).values())


# ---------------------------------------------------------------- Kostka-Foulkes
def kostka_foulkes(n: int) -> tuple[tuple[Partition, ...], list[list[flint.fmpz_poly]]]:
    """K[i][j] = K_{lam_i, mu_j}(t) as fmpz_poly, partitions in reverse-lex order."""
    parts = partitions(n)
    index = {p: i for i, p in enumerate(parts)}
    coeffs: list[list[list[int]]] = [[[] for _ in parts] for _ in parts]
    for j, mu in enumerate(parts):
        for tab in ssyt_content(mu):
            i = index[shape_of(tab)]
            ch = charge(tab)
            row = coeffs[i][j]
            if len(row) <= ch:
                row.extend([0] * (ch + 1 - len(row)))
            row[ch] += 1
    K = [
        [flint.fmpz_poly(coeffs[i][j]) for j in range(len(parts))]
        for i in range(len(parts))
    ]
    return parts, K


def unitri_inverse(K: list[list[flint.fmpz_poly]]) -> list[list[flint.fmpz_poly]]:
    """Inverse of an upper unitriangular matrix of integer polynomials."""
    N = len(K)
    inv = [[ZERO for _ in range(N)] for _ in range(N)]
    for i in range(N):
        inv[i][i] = ONE
    # inv = I - N + N^2 ...; back substitution row by row from the bottom: inv[i][j] = -sum_{i<k<=j} K[i][k] inv[k][j]
    for i in range(N - 1, -1, -1):
        for j in range(i + 1, N):
            s = ZERO
            for k in range(i + 1, j + 1):
                if K[i][k] != 0 and inv[k][j] != 0:
                    s += K[i][k] * inv[k][j]
            inv[i][j] = -s
    return inv


def b_specialised(Kinv, K, shift: flint.fmpz_poly) -> list[list[flint.fmpz_poly]]:
    """b(shift(t), t) = K(t)^{-1} K(shift(t))."""
    N = len(K)
    Ks = [
        [K[i][j](shift) if K[i][j] != 0 else ZERO for j in range(N)] for i in range(N)
    ]
    B = [[ZERO for _ in range(N)] for _ in range(N)]
    for i in range(N):
        for j in range(i, N):
            s = ZERO
            for k in range(i, j + 1):
                if Kinv[i][k] != 0 and Ks[k][j] != 0:
                    s += Kinv[i][k] * Ks[k][j]
            B[i][j] = s
    return B


def to_mpoly_t(p: flint.fmpz_poly):
    return sum(
        (int(c) * T**e for e, c in enumerate(p.coeffs()) if c), CTX.from_dict({})
    )


def to_mpoly_q(p: flint.fmpz_poly):
    return sum(
        (int(c) * Q**e for e, c in enumerate(p.coeffs()) if c), CTX.from_dict({})
    )


def b_bivariate(Kinv, K):
    """b(q,t) as fmpz_mpoly in (q,t)."""
    N = len(K)
    Kt = [[to_mpoly_t(Kinv[i][j]) for j in range(N)] for i in range(N)]
    Kq = [[to_mpoly_q(K[i][j]) for j in range(N)] for i in range(N)]
    zero = CTX.from_dict({})
    B = [[zero for _ in range(N)] for _ in range(N)]
    for i in range(N):
        for j in range(i, N):
            s = zero
            for k in range(i, j + 1):
                if not Kt[i][k].is_zero() and not Kq[k][j].is_zero():
                    s = s + Kt[i][k] * Kq[k][j]
            B[i][j] = s
    return B


def mpoly_to_dict(p) -> dict[str, int]:
    return {f"{a},{b}": int(c) for (a, b), c in p.to_dict().items()}


def mpoly_from_dict(d: dict[str, int]):
    return CTX.from_dict({tuple(int(x) for x in k.split(",")): v for k, v in d.items()})


# ---------------------------------------------------------------- polynomial predicates
def is_unimodal(c: list[int]) -> bool:
    """Weakly increasing then weakly decreasing (no internal-zero exemption)."""
    i = 0
    while i + 1 < len(c) and c[i] <= c[i + 1]:
        i += 1
    while i + 1 < len(c) and c[i] >= c[i + 1]:
        i += 1
    return i == len(c) - 1 if c else True


def has_internal_zero(c: list[int]) -> bool:
    nz = [i for i, x in enumerate(c) if x]
    return bool(nz) and any(c[i] == 0 for i in range(nz[0], nz[-1] + 1))


def is_log_concave(c: list[int]) -> bool:
    return all(c[i] * c[i] >= c[i - 1] * c[i + 1] for i in range(1, len(c) - 1))


# ---------------------------------------------------------------- tableau weights from the paper
def macdonald_psi(tab: Tableau) -> flint.fmpz_poly:
    """Macdonald monomial weight psi_T(t), paper (2.21)."""
    res = ONE
    for r, row in enumerate(tab):
        for c in range(len(row) - 1):
            i = row[c + 1]
            below = [tab[rr][c] for rr in range(r + 1, len(tab)) if len(tab[rr]) > c]
            if i == row[c] or i in below:
                continue
            leg = sum(1 for v in below if v < i)
            res = res * (ONE - X ** (leg + 1))
    return res


def box_weight(tab: Tableau, with_m: bool) -> flint.fmpz_mpoly:
    """Paper's box weight (1.8)/(9.3): prod (q^{ch(x)} - t) over x with coarm>0 and
    T(Left x) < T(x), times q^{ch(x)} elsewhere; with_m multiplies by [m]_t of (1.9)."""
    chs = charge_cells(tab)
    res = CTX.from_dict({(0, 0): 1})
    for r, row in enumerate(tab):
        for c, v in enumerate(row):
            e = chs[(r, c)]
            if c > 0 and row[c - 1] < v:
                res = res * (Q**e - T)
            else:
                res = res * Q**e
    if with_m and len(tab[0]) >= 2:
        m = tab[0][1] - 1 if tab[0][1] != 1 else 1
        res = res * sum((T**i for i in range(m)), CTX.from_dict({}))
    return res
