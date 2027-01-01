"""Cold check (Claude) of RH3 section-8 row tables, bands 0-3 (6.68 to 8.05 deg), atom-only measures.

For each band and unordered row pair, at sample parameters, the maximum atom-only mass (SLSQP over nonnegative
weights, every prefix/suffix norm <= 1, outer atoms at +-b) is compared with the claimed normalised length
2 min(P(p), F*) (band 0) or 2 P(p) (bands 1-3). Pairs whose contacts are both near p are handled in the report by
the local argument of section 6; where atoms fall short there, this is reported as 'local' rather than failed.
Numerical: a cold check of the claim, not a certificate.
"""

from __future__ import annotations

import sys

import numpy as np
from rh1_six import best_mass
from rh3_cold import DEG, Fstar, P, R, p_of

LOCAL_RADIUS = {0: 0.48, 1: 0.41, 2: 0.22, 3: 0.10}


def rows(band: int, A: float):
    if band == 0:
        p0 = 25.5
        return {
            "A": ((p0, 18.5 + A), lambda t: ([19, 21, 23, t, t + A], t)),
            "B": ((p0, p0 + A), lambda t: ([t - A, t, p0 + A, t + A], t)),
            "C": ((21.5, 25.5), lambda z: ([z, z + A, z + 2 * A], z + A)),
            "E": (
                (18.5, 21.5),
                lambda z: ([z + 0.5 * k for k in range(7)] + [z + A, z + 2 * A], z + A),
            ),
            "F": ((0, 0), lambda _: ([p0, p0 + A], None)),
        }
    return {
        "T": ((23.7, 23.7 + A), lambda t: ([t - A, t, t + A], t)),
        "F": ((0, 0), lambda _: ([23.7, 23.7 + A], None)),
    }


def main() -> int:
    bad = 0
    bands = [(0, 7.96, 8.05), (1, 7.25, 7.96), (2, 6.85, 7.25), (3, 6.68, 6.85)]
    for band, lo, hi in bands:
        for A in np.linspace(lo, hi, 4):
            a = R(A)
            p = DEG(p_of(a))
            target = 2 * (min(P(a, p_of(a)), Fstar(a)) if band == 0 else P(a, p_of(a)))
            b = 90 - A / 2
            rw = rows(band, A)
            names = sorted(rw)
            for i, n1 in enumerate(names):
                for n2 in names[i:]:
                    (l1, h1), f1 = rw[n1]
                    (l2, h2), f2 = rw[n2]
                    worst, where, local_short = 9.0, None, 9.0
                    for p1 in np.linspace(l1, h1, 9):
                        for p2 in np.linspace(l2, h2, 9):
                            at1, c1 = f1(p1)
                            at2, c2 = f2(p2)
                            angs = sorted(
                                [R(z) for z in at1]
                                + [-R(z) for z in at2]
                                + [R(b), -R(b)]
                            )
                            tot, _ = best_mass(np.array(angs), np.full(len(angs), 0.3))
                            ratio = tot / target
                            is_local = (
                                c1 is not None
                                and c2 is not None
                                and abs(c1 - p) <= LOCAL_RADIUS[band]
                                and abs(c2 - p) <= LOCAL_RADIUS[band]
                                and (n1, n2) in (("E", "E"), ("T", "T"))
                            )
                            if is_local:
                                local_short = min(local_short, ratio)
                            elif ratio < worst:
                                worst, where = ratio, (p1, p2)
                    ok = worst >= 1 - 1e-7
                    bad += not ok
                    msg = f"  band {band} A={A:.3f} {n1}{n2}: non-local min ratio {worst:.7f}"
                    if local_short < 9:
                        msg += f"; local-range atom-only min {local_short:.7f} (section 6 must supply the rest)"
                    if not ok or local_short < 9:
                        print(msg + ("" if ok else f" at {where}  FAIL"))
    print("RESULT:", "ALL OK" if bad == 0 else f"{bad} FAIL")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
