"""Cold check (Claude, 2026-12-21) of Codex round-1 claim: every reduced 3/q in (0,1) is a non-code.

Rebuilds each relation from the path table in the paper's Section 4, written from the text,
not from Codex's code, then verifies the relation by exact integer matrix multiplication:
A-first run list L is a relation iff A^L1 B^L2 ... == B^Lm A^L(m-1) ... (distinct words: different first letter).
Any list passing the matrix test is a proof for that q, however it was produced.
Exits nonzero on any failure. Usage: python3 -I verify_3q.py [N]
"""

import sys


def mat_mul(X, Y):
    return [[X[i][0] * Y[0][j] + X[i][1] * Y[1][j] for j in range(2)] for i in range(2)]


def prod(runs: list[int], p: int, q: int, first_a: bool) -> list[list[int]]:
    M = [[1, 0], [0, 1]]
    a = first_a
    for k in runs:
        M = mat_mul(M, [[q, k * p], [0, q]] if a else [[q, 0], [k * p, q]])
        a = not a
    return M


def is_relation(runs: list[int], p: int, q: int) -> bool:
    return len(runs) >= 2 and all(k > 0 for k in runs) and prod(runs, p, q, True) == prod(
        runs[::-1], p, q, False
    )


def build(
    p: int, q: int, h: int, pairs: list[tuple[int, int | None]]
) -> list[int] | None:
    """Follow the recurrence of the paper's Section 4. pairs: (a, b) targets; last is (1, None) [rule 1] or (a, -k) [rule 2].
    Returns B-first run list [x1, z1, ..., h] (A/B swapped later), or None if a run is non-integral/non-positive."""
    P, Q = p * p, q * q
    r, s, u, v = 1, h, 0, 1
    runs: list[int] = []
    for idx, (a, b) in enumerate(pairs):
        last = idx == len(pairs) - 1
        num = Q * r - a
        if num <= 0 or num % (P * s):
            return None
        x = num // (P * s)
        if last and b is None:  # rule 1: z = Q (s + u + x v) / a
            num_z = Q * (s + u + x * v)
            if num_z % a:
                return None
            runs += [x, num_z // a, h]
            return runs
        num_z = Q * s - b
        if num_z <= 0 or num_z % a:
            return None
        z = num_z // a
        u_new = Q * (u + x * v)
        v_new = Q * v + P * z * (u + x * v)
        runs += [x, z]
        r, s, u, v = a, b, u_new, v_new
        if last:  # rule 2: b = -k, append B^n, n = Q (v' - a) / (P k)
            k = -b
            num_n = Q * (v - a)
            if k <= 0 or num_n <= 0 or num_n % (P * k):
                return None
            runs += [num_n // (P * k), h]
            return runs
    return None


def path_for(Q: int):
    m9, m7, m16 = Q % 9, Q % 7, Q % 16
    if m9 == 1:
        return 1, [(1, None)]
    if m9 == 4:
        if m7 == 0:
            return 1, [(4, 1), (7, -7)]
        if m7 in (1, 2):
            return 1, [(4, 1), (7, m7), (1, None)]
        if m7 == 4:
            return 1, [(4, -7)]
    if m9 == 7:
        if m7 == 0:
            return 1, [(7, -7)]
        if m7 == 1:
            return 1, [(7, 1), (4, 1), (1, None)]
        if m7 == 2:
            return (1, [(16, -7)]) if m16 == 9 else (1, [(16, 1), (4, -7)])
        if m7 == 4:
            return 2, [(7, 1), (4, 1), (1, None)]
    raise ValueError(f"no path for Q mod 9,7,16 = {m9},{m7},{m16}")


def main(N: int) -> int:
    p, fails, done = 3, [], 0
    for q in range(5, N + 1, 2):
        if q % 3 == 0:
            continue
        h, pairs = path_for(q * q)
        runs = build(p, q, h, pairs)
        # runs start with B in the paper's convention; swapping A<->B (conjugation by J) makes it A-first.
        if runs is None or not is_relation(runs, p, q):
            fails.append(q)
        done += 1
    print(
        f"odd q <= {N}, 3 not dividing q: {done} checked, {len(fails)} failures {fails[:20]}"
    )
    # even q: 3/4 relation scaled by q/4, and 3/(2m) from 3/m doubled
    base34 = [1, 2, 6, 888, 1]
    even_bad = []
    for q in range(4, min(N, 4000) + 1, 2):
        if q % 3 == 0:
            continue
        if q % 4 == 0:
            runs = [x * (q // 4) for x in base34]
        else:
            m = q // 2
            hm, pm = path_for(m * m)
            rm = build(3, m, hm, pm)
            runs = None if rm is None else [2 * x for x in rm]
        if runs is None or not is_relation(runs, 3, q):
            even_bad.append(q)
    print(f"even q <= {min(N, 4000)}: failures {even_bad[:20]}")
    return 1 if fails or even_bad else 0


if __name__ == "__main__":
    sys.exit(main(int(sys.argv[1]) if len(sys.argv) > 1 else 3000))
