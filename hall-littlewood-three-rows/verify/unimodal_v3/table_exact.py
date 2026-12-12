"""The table of Section 7 (proof of Proposition 7.7) and the numerical steps that use it, in exact rationals.

    python3 table_exact.py

For p in {0.24, 0.28, 0.36, 0.42, 0.45} it computes rational upper bounds for S_1, S_2, R = S_1^2 + S_2 (first 40
terms plus the stated tails) and for the bounds of Lemma 7.10, and checks:
  * each printed table entry equals floor(100 x) + 1 for the computed bound x (so it is a strict upper bound);
  * the caps 97, 59, 25, 15 on upsilon (left endpoints) are below D - 2r - 1 at the right endpoints for D = 240,
    namely 104.6, 66.2, 37.4, 23;
  * at p = 0.45: upsilon < 12, omega < 105, z/p^3 < 7;
  * the closing inequalities: D >= 200 puts p <= 0.24 inside r <= D/4 - 2, and 2(D/2 - 14) = D - 28 >= 212 > 105.
Exit status 0 only if every check passes.
"""

from __future__ import annotations

import sys
from fractions import Fraction as Fr

TABLE = {  # 100p: 100 S1, 100 S2, 100 R, 100 ups F, 100 ups G, 100 om F, 100 om G (as printed in the paper)
    24: (2010, 20724, 61111, 9377, 9693, 380879, 325691),
    28: (1377, 9093, 28040, 5578, 5835, 156250, 135789),
    36: (719, 3451, 8607, 2311, 2489, 38322, 35004),
    42: (467, 1867, 4046, 1302, 1441, 15705, 14846),
    45: (381, 1400, 2850, 996, 1118, 10418, 10001),
}
CAPS = [(24, 28, 97), (28, 36, 59), (36, 42, 25), (42, 45, 15)]
D0 = 240


def bounds(p: Fr) -> tuple[Fr, ...]:
    z = 1 - p
    S1 = sum(Fr(j) * z**j / (1 - z**j) for j in range(1, 41)) + 41 * z**41 / p**3
    S2 = (
        sum(Fr(j * j) * z**j / (1 - z**j) ** 2 for j in range(1, 41))
        + 2 * 41**2 * z**41 / p**5
    )
    R = S1 * S1 + S2
    a = z * z / p
    b = z / p**2
    upsF = (S1 + a) / p
    upsG = S1 / p + b
    omF = (R + 2 * S1 * a + 2 * b + a * a + b * b) / p
    omG = R / p + 2 * S1 * b + (z + 3 * z * z) / p**3
    return S1, S2, R, upsF, upsG, omF, omG


def main() -> int:
    fails: list[str] = []
    rows = {}
    for P, printed in TABLE.items():
        vals = bounds(Fr(P, 100))
        rows[P] = vals
        mine = tuple((100 * x).numerator // (100 * x).denominator + 1 for x in vals)
        print(P, mine)
        if mine != printed:
            fails.append(f"table row {P}: computed {mine}, printed {printed}")
    for lo, hi, cap in CAPS:
        ups = max(rows[lo][3], rows[lo][4])
        room = D0 * (1 - 2 * Fr(hi, 100)) - 1
        if not ups < cap < room:
            fails.append(
                f"interval [{lo},{hi}]: ups {float(ups):.3f}, cap {cap}, D-2r-1 {float(room)}"
            )
    p = Fr(45, 100)
    z = 1 - p
    if not (max(rows[45][3:5]) < 12 and max(rows[45][5:7]) < 105 and z / p**3 < 7):
        fails.append("p = 0.45 caps")
    if not (Fr(24, 100) * 200 <= Fr(200, 4) - 2 and D0 - 28 >= 212 > 105):
        fails.append("closing inequalities")
    if fails:
        for f in fails:
            print("FAIL", f)
        print("VALIDATION FAILED")
        return 1
    print("ALL PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
