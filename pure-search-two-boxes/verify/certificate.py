"""Exact certificate for "The best way to search two boxes" (standard library only).

Run:  python3 certificate.py

Two boxes, unit search times, overlook probability r = 1/m. For a sequence xi, u_i(xi) = sum_s r^{n_i(s)},
n_i(s) = looks at box i among the first s positions.

1. Reproduces the source's numbers: 31/12 for q = 2/3, its closed form for every m, and 7/2 for m = 2.
2. For m = 3..120, checks every identity and inequality of the proof in exact rational arithmetic:
   the tail values Z1, Z2 of (2^{m-1} 1^{m-1}) repeated, the budgets after "1, 2", V < 3, and the two
   deviation bounds (Lemma 4 (a) and (b)) against the budgets.
3. For m = 3..7, enumerates every {1,2}-prefix of length 4m that the single-box tail bound (Lemma 2) cannot
   exclude: exactly the prefixes of xi* and of its mirror survive.
All arithmetic is in Fraction. Checks raise SystemExit, so they also run under python -O.
"""

import sys
from fractions import Fraction as Fr


def need(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit("FAIL: " + msg)


def u_periodic(prefix: list, period: list, r: Fr) -> tuple:
    """Exact (u1, u2) of prefix followed by period repeated forever."""
    S, n = [Fr(0), Fr(0)], [0, 0]
    for x in prefix:
        for i in (0, 1):
            S[i] += r ** n[i]
        n[x - 1] += 1
    T, k = [Fr(0), Fr(0)], [0, 0]
    for x in period:
        for i in (0, 1):
            T[i] += r ** k[i]
        k[x - 1] += 1
    return tuple(S[i] + r ** n[i] * T[i] / (1 - r ** k[i]) for i in (0, 1))


def source_values() -> None:
    need(
        u_periodic([1, 2], [2, 2, 1, 1], Fr(1, 3)) == (Fr(31, 12), Fr(31, 12)),
        "31/12 for q = 2/3",
    )
    need(u_periodic([1, 2], [2, 1], Fr(1, 2)) == (Fr(7, 2), Fr(7, 2)), "7/2 for m = 2")
    print("source values: q = 2/3 gives 31/12; m = 2 gives 7/2")


def proof_steps(M: int) -> None:
    for m in range(3, M + 1):
        r = Fr(1, m)
        rho = r ** (m - 1)
        delta = (m - 1) * rho / (1 - rho)
        Z1 = m - 1 + 1 / (1 - r) + delta
        Z2 = 1 / (1 - r) + delta
        tau = [2] * (m - 1) + [1] * (m - 1)
        need(u_periodic([], tau, r) == (Z1, Z2), f"Lemma 3 at m={m}")
        V = 1 + r + r * Z1
        need(V == 2 + r * Z2, f"budgets after 1,2 at m={m}")
        need(V == 2 + Fr(1, m - 1) + Fr(m - 1, m**m - m), f"closed form at m={m}")
        need(
            V == 2 + Fr(1, m) + Fr(m ** (m - 2) + m - 2, (m - 1) * (m ** (m - 1) - 1)),
            f"source form at m={m}",
        )
        need(u_periodic([1, 2], tau, r) == (V, V), f"xi* attains V at m={m}")
        need(V < 3, f"V < 3 at m={m}")
        need(m * rho == r ** (m - 2) and m * rho > delta, f"m rho > delta at m={m}")
        for j in range(m - 1):  # (a): first box-1 look at position j <= m-2
            lb = sum((r**s for s in range(j + 1)), Fr(0)) + r**j / (1 - r)
            need(lb == 1 / (1 - r) + r**j and lb > Z2, f"deviation (a) j={j} at m={m}")
        for k in range(m - 1):  # (b): box-2 look after k box-1 looks, k <= m-2
            lb = m + sum((r**i for i in range(1, k + 1)), Fr(0)) + r**k / (1 - r)
            need(
                lb == m + r / (1 - r) + r**k and lb > Z1,
                f"deviation (b) k={k} at m={m}",
            )
    print(f"proof steps: every identity and inequality holds exactly for m = 3..{M}")


def census(m: int) -> None:
    r = Fr(1, m)
    V = 2 + Fr(1, m - 1) + Fr(m - 1, m**m - m)
    live = [((), Fr(0), Fr(0), 0, 0)]
    for _ in range(4 * m):
        nxt = []
        for pre, S1, S2, a, b in live:
            for x in (1, 2):
                nS1, nS2 = S1 + r**a, S2 + r**b
                na, nb = a + (x == 1), b + (x == 2)
                if (
                    nS1 + r**na / (1 - r) <= V and nS2 + r**nb / (1 - r) <= V
                ):  # Lemma 2 lower bounds
                    nxt.append((pre + (x,), nS1, nS2, na, nb))
        live = nxt
    star = ([1, 2] + ([2] * (m - 1) + [1] * (m - 1)) * 4)[: 4 * m]
    mirror = [3 - x for x in star]
    got = sorted(list(p[0]) for p in live)
    need(got == sorted([star, mirror]), f"census at m={m}: survivors {got}")
    print(
        f"census m={m}: of all 2^{4 * m} prefixes of length {4 * m}, only xi* and its mirror survive"
    )


def main() -> int:
    source_values()
    proof_steps(120)
    for m in range(3, 8):
        census(m)
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
