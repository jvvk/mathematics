"""Independent check of the deterministic steps in Codex's MO 513971 proof (route-r1/proof.md). Claude, 29 Dec 2026.

Shares no code with Codex. Label-tracking stable sorts in pure Python.

1. Exhaustive over every m x N binary matrix with m*N <= 12 (and m, N <= 6):
   (2) T <= 2 min(m, N) + 2; after the j-th row sort the first j row labels never move again (j <= m); the same for
   columns from time 2; (3) V <= T <= U + 1; the first unchanged sort at a time >= 2 is at T + 1.
2. Random rectangles: build P, A, K, B, F exactly as in Section 3 (with small h, r so that the hypotheses can hold),
   test the deterministic hypotheses, and when they hold check Section 4: step s of F (starting with a row sort) is
   the restriction to (B, A) of step s + 1 of M with roles exchanged, for all s; and U(M) <= U(F) + 2.
3. Random squares: build S and M as in Section 6 and check T(M) <= T(square) <= T(M) + 1 when the hypotheses hold.

Run: python3 check_sort.py   (writes check_sort.txt)
"""

from __future__ import annotations

import itertools
import math
import random
from pathlib import Path

OUT = Path(__file__).resolve().parent / "check_sort.txt"


def run(M: list[list[int]], steps: int | None = None):
    """Alternate stable lex sorts from the identity orders, starting with rows. Returns the list of states
    (row order, column order) at times 0, 1, 2, ... until two consecutive unchanged sorts after time >= 2,
    or `steps` sorts if given."""
    m, N = len(M), len(M[0])
    ro, co = list(range(m)), list(range(N))
    states = [(tuple(ro), tuple(co))]
    t = 0
    while True:
        t += 1
        if t % 2 == 1:
            ro = sorted(ro, key=lambda i: tuple(M[i][j] for j in co))
        else:
            co = sorted(co, key=lambda j: tuple(M[i][j] for i in ro))
        states.append((tuple(ro), tuple(co)))
        if steps is not None:
            if t >= steps:
                return states
        elif t >= 3 and states[-1] == states[-2] == states[-3]:
            return states
        assert t < 10 * (m + N) + 10


def matrix_at(M, st):
    ro, co = st
    return tuple(tuple(M[i][j] for j in co) for i in ro)


def is_sorted_both(A) -> bool:
    rows = list(A)
    cols = list(zip(*A))
    return rows == sorted(rows) and cols == sorted(cols)


def T_of(M, states) -> int:
    for t in range(1, len(states)):
        if is_sorted_both(matrix_at(M, states[t])):
            return t
    raise AssertionError


def U_of(states) -> int:
    U = 1
    for t in range(1, len(states)):
        if t % 2 == 1 and t > 1 and states[t][0] != states[t - 1][0]:
            U = t
    return U


def V_of(states, w: int) -> int:
    V = 0
    for t in range(2, len(states), 2):
        if states[t][1][:w] != states[t - 1][1][:w]:
            V = t
    return V


def exhaustive(log) -> None:
    count = 0
    for m in range(1, 7):
        for N in range(1, 7):
            if m * N > 12:
                continue
            for bits in itertools.product((0, 1), repeat=m * N):
                M = [list(bits[i * N : (i + 1) * N]) for i in range(m)]
                st = run(M)
                T = T_of(M, st)
                assert T <= 2 * min(m, N) + 2, (M, T)
                # first unchanged sort at time >= 2 is at T + 1
                first = next(t for t in range(2, len(st)) if st[t] == st[t - 1])
                assert first == T + 1, (M, first, T)
                # row permanence: after the j-th row sort (time 2j - 1) the first j row labels never move
                for j in range(1, m + 1):
                    t0 = 2 * j - 1
                    if t0 < len(st):
                        assert all(
                            st[t][0][:j] == st[t0][0][:j] for t in range(t0, len(st))
                        ), (M, j)
                # column permanence from time 2: after the j-th column sort (time 2j)
                for j in range(1, N + 1):
                    t0 = 2 * j
                    if t0 < len(st):
                        assert all(
                            st[t][1][:j] == st[t0][1][:j] for t in range(t0, len(st))
                        ), (M, j)
                w = int(math.floor(N**0.75))
                V, U = V_of(st, w), U_of(st)
                assert V <= T <= U + 1, (M, V, T, U)
                count += 1
    log(
        f"[1] exhaustive m*N <= 12: {count} matrices; (2), row/column permanence, (3) and the T+1 rule all hold"
    )


def coupling(log, trials: int, rng: random.Random) -> None:
    met = 0
    for _ in range(trials):
        m, N = rng.randint(22, 28), rng.randint(600, 900)
        h = 10
        M = [[rng.randint(0, 1) for _ in range(N)] for _ in range(m)]
        X = list(range(h))
        prov = sorted(range(m), key=lambda i: tuple(M[i][j] for j in X))
        if len({tuple(M[i][j] for j in X) for i in range(m)}) < m:
            continue
        Z0 = [sum(all(M[i][j] == 0 for j in range(c)) for i in range(m)) for c in range(h + 1)]
        kk = 1
        if Z0[kk] - Z0[kk + 1] < 6:
            continue
        r = rng.randint(Z0[kk + 1] + 1, Z0[kk] - 5)  # the deterministic step only needs Z_{k+1} < r < Z_k
        P = prov[:r]
        Y = list(range(h, N))
        B = [j for j in Y if all(M[i][j] == 0 for i in P)]
        rest = [i for i in prov if i not in P]
        # basic event items 2, 3
        ok = all(
            any(
                all(M[prov[x]][j] == 0 for x in range(i + 1)) and M[prov[jj]][j] == 1
                for j in Y
            )
            for i in range(r)
            for jj in range(i + 1, m)
        )
        ok = ok and len({tuple(M[i][j] for j in B) for i in rest}) == len(rest)
        Z = [
            sum(all(M[i][j] == 0 for j in range(c)) for i in range(m))
            for c in range(h + 1)
        ]
        ks = [c for c in range(h) if Z[c] >= r and Z[c + 1] < r]
        if not ok or not ks or Z[ks[0]] - r < 1:
            continue
        k = ks[0]
        ok = all(
            any(all(M[i][c] == 0 for c in range(ii)) and M[i][j] == 1 for i in range(m))
            for ii in range(1, k + 2)
            for j in range(ii, h)
        )
        K = list(range(k))
        A = [i for i in prov if i not in P and all(M[i][c] == 0 for c in K)]
        assert prov[r : r + len(A)] == A
        Fm = [[M[i][j] for i in A] for j in B]  # b x a, rows = B, columns = A
        ok = (
            ok
            and len(B) > 0
            and len({tuple(rw) for rw in Fm}) == len(B)
            and all(any(rw) for rw in Fm)
        )
        if not ok:
            continue
        J = sorted(set(K) | set(B))
        assert J == [j for j in range(N) if all(M[i][j] == 0 for i in P)], (
            "J = K u B failed"
        )
        met += 1
        stM, stF = run(M), run(Fm)
        L = max(len(stF), len(stM)) + 2
        stM += [stM[-1]] * (L - len(stM))
        stF += [stF[-1]] * (L - len(stF))
        for s in range(1, L - 1):
            frow = [B[x] for x in stF[s][0]]
            fcol = [A[x] for x in stF[s][1]]
            prow = [i for i in stM[s + 1][0] if i in set(A)]
            pcol = [j for j in stM[s + 1][1] if j in set(B)]
            assert frow == pcol and fcol == prow, ("coupling", s)
        assert U_of(run(M)) <= U_of(run(Fm)) + 2
    log(
        f"[2] coupling (Section 4): {met} of {trials} random rectangles met the deterministic hypotheses; "
        f"all passed step s of F = step s+1 of M, and U(M) <= U(F) + 2"
    )


def square(log, trials: int, rng: random.Random) -> None:
    met = agree = extra = 0
    for _ in range(trials):
        n = rng.randint(24, 60)
        d = rng.randint(2, 3)
        Q = [[rng.randint(0, 1) for _ in range(n)] for _ in range(n)]
        S = [i for i in range(n) if all(Q[i][c] == 0 for c in range(d))]
        cols = list(range(d, n))
        if len(S) < 2:
            continue
        ok = all(
            any(all(Q[i][c] == 0 for c in range(ii)) and Q[i][j] == 1 for i in range(n))
            for ii in range(1, d)
            for j in range(ii, d)
        )
        Mc = [tuple(Q[i][j] for i in S) for j in cols]
        ok = ok and len(set(Mc)) == len(cols) and all(any(v) for v in Mc)
        # witnesses for the first d columns against the rest, using S
        if not ok:
            continue
        met += 1
        Msub = [[Q[i][j] for j in cols] for i in S]
        Tq, Tm = T_of(Q, run(Q)), T_of(Msub, run(Msub))
        assert Tm <= Tq <= Tm + 1, (Tm, Tq)
        agree += Tq == Tm
        extra += Tq == Tm + 1
    log(
        f"[3] square to rectangle (Section 6): {met} of {trials} met the hypotheses; T(M) <= T(square) <= T(M)+1 "
        f"in all ({agree} equal, {extra} one extra)"
    )


def main() -> None:
    lines: list[str] = []

    def log(s: str) -> None:
        print(s, flush=True)
        lines.append(s)

    rng = random.Random(513971)
    exhaustive(log)
    coupling(log, 20000, rng)
    square(log, 3000, rng)
    OUT.write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
