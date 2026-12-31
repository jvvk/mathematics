"""Claude independent filter for cats round 4 (no code shared with Codex's filter.py).

Input: lines 'a_0 ... a_d' (ascending) from enum. Keeps (q, P) where P is irreducible over Z, every root z has
399/500 <= |z| <= 500/399, q is a real root in (8/9, 1), and no root z with |z| < q satisfies
(1 + |z|^17)/(9|1 - z|) + (|z|/q)(1/(9(1 - q)) - 1) < 1 (triangle-inequality test on the part containing 1).
Roots by mpmath.polyroots at 50 digits; decisions are flagged if within 1e-30 of a threshold (none expected).
Prints 'q coeffs' with q to 12 places.
"""

import sys

import mpmath as mp
from sympy import Poly, factor_list, symbols

mp.mp.dps = 50
X = symbols("x")
LO, HI = mp.mpf(399) / 500, mp.mpf(500) / 399
EPS = mp.mpf(10) ** -30


def irreducible(c: list[int]) -> bool:
    _, facs = factor_list(Poly(list(reversed(c)), X).as_expr())
    return (
        len(facs) == 1
        and facs[0][1] == 1
        and Poly(facs[0][0], X).degree() == len(c) - 1
    )


def survivors(c: list[int]) -> list[mp.mpf]:
    roots = mp.polyroots(list(reversed(c)), maxsteps=2000, extraprec=200)
    for z in roots:
        r = abs(z)
        if r < LO - EPS or r > HI + EPS:
            return []
        if abs(r - LO) < EPS or abs(r - HI) < EPS:
            print("TIE annulus", c, file=sys.stderr)
    qs = [
        mp.re(z) for z in roots if abs(mp.im(z)) < EPS and mp.mpf(8) / 9 < mp.re(z) < 1
    ]
    out = []
    for q in qs:
        bad = False
        for z in roots:
            r = abs(z)
            if r < q - EPS:
                val = (1 + r**17) / (9 * abs(1 - z)) + r / q * (1 / (9 * (1 - q)) - 1)
                if abs(val - 1) < EPS:
                    print("TIE test", c, file=sys.stderr)
                if val < 1:
                    bad = True
                    break
        if not bad:
            out.append(q)
    return out


def main() -> None:
    for line in sys.stdin:
        c = list(map(int, line.split()))
        if not c:
            continue
        if sum(c) == 0 or sum(x * (-1) ** i for i, x in enumerate(c)) == 0:
            continue
        if not irreducible(c):
            continue
        qs = survivors(c)
        if qs:
            for q in qs:
                print(mp.nstr(q, 12), " ".join(map(str, c)))


if __name__ == "__main__":
    main()
