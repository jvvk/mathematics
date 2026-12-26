"""Random stress test of the product lemma (Lemma 8), in exact rational arithmetic.

Each factor is a random positive sequence a_0..a_d built to pass the test of Definition 7 for a random h >= 0:
u_j = (j+1+h) a_{j+1}/a_j must satisfy u_{j+1} - u_j <= 1. The sequence is grown from the left, choosing
u_{j+1} at random below u_j + 1 (and often above u_j, so that factors are far from log-concave). Products of
two to five factors are checked for the precise conclusion of Lemma 8: no k >= 1 with dP_k <= 0 < dP_{k+1}.
"""

import sys
from fractions import Fraction as Q
from random import Random

if sys.flags.optimize:
    raise SystemExit("run without -O: the checks use assert")


def factor(rng: Random) -> list[Q]:
    d = rng.randint(1, 7)
    h = Q(rng.randint(0, 12), rng.randint(1, 3))
    a = [Q(1)]
    u = Q(rng.randint(1, 400), rng.randint(1, 4))
    for j in range(d):
        a.append(a[-1] * u / (j + 1 + h))
        # next u: anywhere in (0, u + 1], biased towards growth by up to one per step
        u = max(
            Q(1, 1000), u + 1 - Q(rng.randint(0, 3000), 1000) * rng.choice([0, 0, 1, 3])
        )
    assert passes(a, h)
    return a


def passes(a: list[Q], h: Q) -> bool:
    u = [(j + 1 + h) * a[j + 1] / a[j] for j in range(len(a) - 1)] + [Q(0)]
    return all(u[j + 1] - u[j] <= 1 for j in range(len(u) - 1))


def multiply(a: list[Q], b: list[Q]) -> list[Q]:
    c = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def no_rise_after_fall(p: list[Q]) -> bool:
    d = [p[0]] + [p[k] - p[k - 1] for k in range(1, len(p))] + [-p[-1]]
    return not any(d[k] <= 0 < d[k + 1] for k in range(1, len(d) - 1))


def main() -> None:
    rng = Random(20261226)
    n = nonlc = 0
    for _ in range(20000):
        fs = [factor(rng) for _ in range(rng.randint(2, 5))]
        p = fs[0]
        for f in fs[1:]:
            p = multiply(p, f)
        assert no_rise_after_fall(p), fs
        nonlc += any(
            f[j] ** 2 < f[j - 1] * f[j + 1] for f in fs for j in range(1, len(f) - 1)
        )
        n += 1
    # control: (1, 1, 10) fails the test for every h, and its square is not unimodal
    assert not any(passes([Q(1), Q(1), Q(10)], Q(h, 4)) for h in range(400))
    assert not no_rise_after_fall(multiply([Q(1), Q(1), Q(10)], [Q(1), Q(1), Q(10)]))
    assert n == 20000 and nonlc > 2000
    print(
        f"products {n}, with a non-log-concave factor {nonlc}, all without a rise after a fall: PASS"
    )


if __name__ == "__main__":
    main()
