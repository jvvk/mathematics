"""Claude: rigorous arb ball for a real box [x0, x1] (replaces arb(str(mid), str(rad)), whose 15-digit str rounding left
gaps of ~1e-16 between adjacent boxes; found 30 Dec 2026). Endpoints are converted exactly (mpf/float via mantissa and
exponent, int, Fraction or decimal string as a rigorous ball), joined by union, and widened outward by
1e-15*max|x| + 1e-40, which covers the rounding of decimal root endpoints into 53-bit mpf (<= 1.2e-16*|x|)."""
from fractions import Fraction
from flint import arb
from mpmath import mpf
def exact(x) -> arb:
    if isinstance(x, arb): return x
    if isinstance(x, int): return arb(x)
    if isinstance(x, Fraction): return arb(x.numerator)/x.denominator
    if isinstance(x, str): return arb(x)
    m, e = mpf(x).man_exp
    return arb(int(m))*arb(2)**int(e) if m else arb(0)
def ball(x0, x1) -> arb:
    lo, hi = exact(x0), exact(x1)
    b = lo.union(hi)
    big = max(abs(float(mpf(x0))), abs(float(mpf(x1)))) if not isinstance(x0, arb) else float(abs(b).upper())
    return b + arb(0, 1e-15*big + 1e-40)
