"""Independent recheck of the window computation in the paper (Section 4 and the proof of Theorem 1).

Shares no code with the Lean kernel computation (Window.lean). Exact rational arithmetic.

Window problem: x_0, x_1 = (0, 1) after rotation; for i < w the colours x_i, x_{i+1}, x_{i+2} together with the
offer h_i cover {0, 1, 2}; h_i is blank with probability 1/2 and each colour with probability 1/6. A target
(b, b + 1) is reached if some sequence ends with (x_w, x_{w+1}) = (b, b + 1).

Checks, each an assertion (nonzero exit on failure):
  1. the set-of-pairs transfer agrees with brute force over all words and sequences for w = 1..5;
  2. at w = 84 the failure weights 6^84 * P(miss) for targets (0,1), (1,2), (2,0) are the paper's 0, F_1, F_2;
  3. M_84 = 3 (F_1 + F_2) is the paper's constant, and p = M_84 / (18 * 6^84);
  4. d = 2(3w+5) + 2B + w(B+w) = 29242 at w = 84, B = 252, and e p (d+1) < 0.9444 < 1 with e < 2719/1000;
  5. at w = 83 (B = 249) the same test fails (value above 1).
"""

from __future__ import annotations

import sys
from fractions import Fraction
from itertools import product
from math import factorial

COLOURS = (0, 1, 2)
BLANK = None
OFFERS: list[tuple[int | None, Fraction]] = [(BLANK, Fraction(1, 2))] + [
    (c, Fraction(1, 6)) for c in COLOURS
]

F1 = 7535114620180877916347227994865682345462389290332794189453125
F2 = 8972702875374166871521964579267934193680263797306170220330125
M84 = 49523452486665134363607577722400849617427959262916893229349750


def covers(a: int, b: int, c: int, h: int | None) -> bool:
    seen = {a, b, c}
    if h is not BLANK:
        seen.add(h)
    return len(seen) == 3


def miss_by_target(w: int) -> list[Fraction]:
    """P(target (b, b+1) unreachable) for b = 0, 1, 2, by the transfer over sets of pairs."""
    dist: dict[frozenset[tuple[int, int]], Fraction] = {
        frozenset({(0, 1)}): Fraction(1)
    }
    for _ in range(w):
        new: dict[frozenset[tuple[int, int]], Fraction] = {}
        for state, pr in dist.items():
            for h, q in OFFERS:
                nxt = frozenset(
                    (b, c) for (a, b) in state for c in COLOURS if covers(a, b, c, h)
                )
                new[nxt] = new.get(nxt, Fraction(0)) + pr * q
        dist = new
    return [
        sum((pr for s, pr in dist.items() if (b, (b + 1) % 3) not in s), Fraction(0))
        for b in COLOURS
    ]


def miss_brute(w: int) -> list[Fraction]:
    out = [Fraction(0)] * 3
    for word in product([BLANK, *COLOURS], repeat=w):
        weight = Fraction(1)
        for h in word:
            weight *= Fraction(1, 2) if h is BLANK else Fraction(1, 6)
        ends: set[tuple[int, int]] = set()
        for tail in product(COLOURS, repeat=w):
            x = [0, 1, *tail]
            if all(covers(x[i], x[i + 1], x[i + 2], word[i]) for i in range(w)):
                ends.add((x[w], x[w + 1]))
        for b in COLOURS:
            if (b, (b + 1) % 3) not in ends:
                out[b] += weight
    return out


E_UPPER = sum(Fraction(1, factorial(k)) for k in range(7)) + Fraction(
    1, factorial(7)
) / (1 - Fraction(1, 8))


def lll_value(w: int, B: int) -> tuple[Fraction, int, Fraction]:
    miss = miss_by_target(w)
    p = (
        Fraction(1, 2) * sum(miss) / 3
    )  # coin selects the candidate; start and target classes uniform
    d = 2 * (3 * w + 5) + 2 * B + w * (B + w)
    return p, d, E_UPPER * p * (d + 1)


def main() -> int:
    for w in range(1, 6):
        assert miss_by_target(w) == miss_brute(w), w
    print("transfer == brute force for w = 1..5")

    miss = miss_by_target(84)
    weights = [m * 6**84 for m in miss]
    assert weights == [0, F1, F2], weights
    assert M84 == 3 * (F1 + F2)
    print("w = 84 failure weights:", weights)

    assert Fraction(271828, 100000) < E_UPPER < Fraction(2719, 1000)
    p, d, val = lll_value(84, 252)
    assert p == Fraction(M84, 18 * 6**84)
    assert d == 29242
    assert val < Fraction(9444, 10000)
    print(
        f"w = 84, B = 252: p = {float(p):.6e}, d = {d}, e p (d+1) <= {float(val):.6f} < 1"
    )

    p83, d83, val83 = lll_value(83, 249)
    assert val83 > 1
    print(
        f"w = 83, B = 249: e p (d+1) about {float(val83):.4f} > 1 (test fails, as stated)"
    )
    print("ALL CHECKS PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
