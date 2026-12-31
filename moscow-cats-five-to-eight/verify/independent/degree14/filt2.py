"""Fast front end for filt.py (Claude). numpy roots screen each polynomial; a polynomial is dropped only when
numpy shows a root outside the annulus, or a root failing the part-containing-1 test, by margin > 1e-4. Anything
closer goes to filt.py's 50-digit path. Dropping on numpy is safe: an irreducible P has simple roots, whose double
precision error for these degree <= 14 small-coefficient inputs is far below 1e-4; a reducible P is dropped anyway."""
import sys
import numpy as np
import filt

LO, HI, M = 399 / 500, 500 / 399, 1e-4


def clearly_out(c: list[int]) -> bool:
    r = np.roots(c[::-1])
    a = np.abs(r)
    if (a < LO - M).any() or (a > HI + M).any():
        return True
    qs = [z.real for z in r if abs(z.imag) < 1e-9 and 8 / 9 + M < z.real < 1 - M]
    if not qs and not any(abs(z.imag) < 1e-6 and 8 / 9 - M < z.real < 1 + M for z in r):
        return True  # no real root anywhere near (8/9, 1)
    if not qs:
        return False
    for q in qs:  # every eligible q must fail the test clearly
        ok = False
        for z in r:
            s = abs(z)
            if s < q - M:
                val = (1 + s**17) / (9 * abs(1 - z)) + s / q * (1 / (9 * (1 - q)) - 1)
                if val < 1 - M:
                    ok = True
                    break
        if not ok:
            return False
    return True


def main() -> None:
    for line in sys.stdin:
        c = list(map(int, line.split()))
        if not c or clearly_out(c):
            continue
        if sum(c) == 0 or sum(x * (-1) ** i for i, x in enumerate(c)) == 0 or not filt.irreducible(c):
            continue
        for q in filt.survivors(c):
            print(filt.mp.nstr(q, 12), " ".join(map(str, c)))


if __name__ == "__main__":
    main()
