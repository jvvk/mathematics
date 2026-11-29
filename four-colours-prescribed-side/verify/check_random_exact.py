"""Check Proposition 2 on random parallelograms with exact rational coordinates.

The colouring is c(x, y) = floor(2xy) mod 4. For each sample we build an area-1 parallelogram with a horizontal
side, (x, y), (x + d, y), (x', y + h), (x' + d, y + h) with d*h = +-1, or the vertical analogue, using Fractions, and
check that its four corners do not all have one colour. Exits nonzero on any failure.
"""
from __future__ import annotations

import math
import random
import sys
from fractions import Fraction as F

if not __debug__:
    sys.exit("refusing to run under python -O")

MOD = 4          # number of colours
AREA = F(1)      # area of the tested parallelograms
SAMPLES = 400_000


def colour(x: F, y: F) -> int:
    return math.floor(2 * x * y) % MOD


def rand_q(rng: random.Random, span: int = 40, den: int = 60) -> F:
    return F(rng.randint(-span * den, span * den), rng.randint(1, den))


def corners(rng: random.Random, vertical: bool) -> list[tuple[F, F]]:
    d = rand_q(rng, 6, 30)
    while d == 0:
        d = rand_q(rng, 6, 30)
    h = AREA / d * rng.choice((1, -1))
    x, y, x2 = rand_q(rng), rand_q(rng), rand_q(rng)
    pts = [(x, y), (x + d, y), (x2, y + h), (x2 + d, y + h)]
    return [(b, a) for a, b in pts] if vertical else pts


def main() -> int:
    rng = random.Random(20261129)
    bad = 0
    for i in range(SAMPLES):
        pts = corners(rng, vertical=bool(i % 2))
        if len({colour(*p) for p in pts}) == 1:
            bad += 1
    fig = [(F(6, 5), F(3, 5)), (F(11, 5), F(3, 5)), (F(7, 5), F(8, 5)), (F(12, 5), F(8, 5))]
    fig_ok = [colour(*p) for p in fig] == [1, 2, 0, 3]
    print(f"samples {SAMPLES}, colours {MOD}, area {AREA}: monochromatic {bad}; Figure 1 colours ok: {fig_ok}")
    if not (bad == 0 and fig_ok):
        print("FAIL: claim violated")
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
