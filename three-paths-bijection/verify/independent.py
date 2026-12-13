"""Independent check of the note (Claude). Shares no code with circles.py or verify.cpp.

Implements the forward map of Theorem 1 from the text of the note and checks, for every m + n <= T
(default 6; pass T as the first argument):
  * Lemma 2: exactly one position satisfies the cycle-lemma condition, and it is the step entering the
    first minimum;
  * Lemma 3: exactly two good positions, the second one given by the last visit to height 1;
  * Proposition 4 + Theorem 1: the forward map is injective on D and its image is exactly
    P disjoint-union {0..L-1} x X(m, n), with X enumerated by brute force from the definition;
  * identity (2) and the product formula (1);
  * the two worked examples of Section 5.
Exits nonzero on any failure; refuses to run under python -O (assertions would be stripped).
"""

import sys
from itertools import combinations
from math import comb, factorial

if not __debug__:
    sys.exit("refusing to run under python -O")


def W(s: int, k: int):
    for S in combinations(range(s), k):
        yield tuple(1 if i in S else 0 for i in range(s))


def below(lo, hi) -> bool:
    """Path lo (1 = north) weakly below path hi: every prefix of lo has at most as many ones."""
    x = y = 0
    for p, q in zip(lo, hi):
        x += p
        y += q
        if x > y:
            return False
    return True


def X(m: int, n: int) -> set:
    P = list(W(m + n, n))
    return {(a, b, c) for a in P for b in P if below(b, a) for c in P if below(c, a)}


def heights_from(p, q, L: int, u: int) -> list:
    N = 2 * L
    h = [0]
    for i in range(N):
        j = (u + i) % N
        h.append(h[-1] + p[j % L] - q[j])
    return h


def good(p, q, L: int, u: int) -> bool:
    return min(heights_from(p, q, L, u)[1:]) > 0


def fwd(a, b, L: int):
    N = 2 * L
    H = heights_from(a, b, L, 0)
    assert H[N] == -1
    k = H.index(min(H))
    r = k - 1
    # Lemma 2: r is the only position whose first step is -1 with all heights >= -1
    cyc = [
        u
        for u in range(N)
        if heights_from(a, b, L, u)[1] == -1 and min(heights_from(a, b, L, u)[1:]) >= -1
    ]
    assert cyc == [r], (cyc, r)
    assert a[r % L] == 0 and b[r] == 1
    p = list(a)
    q = list(b)
    p[r % L] = 1
    q[r] = 0
    p = tuple(p)
    q = tuple(q)
    gs = [u for u in range(N) if good(p, q, L, u)]
    # Lemma 3: two good positions; the other is u + (last visit to height 1)
    assert len(gs) == 2 and r in gs, gs
    for u in gs:  # Lemma 3 from each good start
        hu = heights_from(p, q, L, u)
        assert (u + max(i for i, y in enumerate(hu) if y == 1)) % N in gs and hu[1] == 1
    h = heights_from(p, q, L, r)
    last1 = max(i for i, y in enumerate(h) if y == 1)
    other = (r + last1) % N
    assert set(gs) == {r, other}
    d = (other - r) % N
    assert d <= L, (
        d,
        L,
    )  # Proposition 4: distance to the other good position at most L
    if d == L and r >= L:
        alpha = tuple(p[(r + i) % L] for i in range(1, L))
        beta = tuple(q[(r + i) % N] for i in range(1, L))
        gamma = tuple(q[(r + L + i) % N] for i in range(1, L))
        assert q[(r + L) % N] == 0
        return ("X", r - L, (alpha, beta, gamma))
    return ("P", p, q)


def f_formula(m: int, n: int) -> int:
    num = factorial(m + n + 1) * factorial(2 * m + 2 * n + 1)
    den = (
        factorial(m + 1)
        * factorial(2 * m + 1)
        * factorial(n + 1)
        * factorial(2 * n + 1)
    )
    assert num % den == 0
    return num // den


def word(s: str):
    return tuple(int(c) for c in s)


def main() -> None:
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    if not 0 <= T <= 8:
        sys.exit(f"bound must be between 0 and 8, got {T}")
    # Worked examples (Section 5)
    assert fwd(word("00110"), word("0000111101"), 5) == (
        "X",
        1,
        (word("1100"), word("1010"), word("0011")),
    )
    assert fwd(word("01100"), word("1010110010"), 5) == (
        "P",
        word("11100"),
        word("1010100010"),
    )
    total = 0
    for t in range(T + 1):
        for n in range(t + 1):
            m, L = t - n, t + 1
            img = [fwd(a, b, L) for a in W(L, n) for b in W(2 * L, 2 * n + 1)]
            Pimg = [(x[1], x[2]) for x in img if x[0] == "P"]
            Ximg = [(x[1], x[2]) for x in img if x[0] == "X"]
            Pset = {(p, q) for p in W(L, n + 1) for q in W(2 * L, 2 * n)}
            Xm = X(m, n)
            Xset = {(j, tr) for j in range(L) for tr in Xm}
            assert len(set(Pimg)) == len(Pimg) and set(Pimg) == Pset, (m, n, "P")
            assert len(set(Ximg)) == len(Ximg) and set(Ximg) == Xset, (m, n, "X")
            f = len(Xm)
            assert L * f == comb(L, n) * comb(2 * L, 2 * n + 1) - comb(L, n + 1) * comb(
                2 * L, 2 * n
            ), (m, n)
            assert f == f_formula(m, n), (m, n, f)
            total += len(img)
        print(
            f"m+n={t}: Lemmas 2-3, Proposition 4, Theorem 1, (1), (2) checked for all n",
            flush=True,
        )
    print(f"ALL OK: {total} inputs, m+n <= {T}")


if __name__ == "__main__":
    main()
