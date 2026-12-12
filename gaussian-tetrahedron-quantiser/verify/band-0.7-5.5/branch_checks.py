"""Branch guard for certify_band.py (upper band, 0.7 <= m <= 5.5).

closed_form.closed() chooses its integration region from the lower endpoint of two
interval quantities: the discriminant `disc` (when b > 0) and `alpha` (when b = 0).
A wrong choice could only be made when the interval contains the threshold. This
script recomputes those two quantities, by the formulas of closed(), at every one of
the 122 polygon vertices in the same 600-digit interval arithmetic, and fails if any
of them contains 0. The other branches in closed_form.py
(infinite endpoints, and which tail of the normal distribution is subtracted) give
valid enclosures whichever way they go. The script also runs closed() once per vertex
with every call of certify_node1.cdf checked: series calls need |x| < 40 and
continued-fraction calls need an interval that excludes 0.

Exit status is 0 only if every branch is separated.
"""

import json
import sys
from pathlib import Path

import mpmath as mp
import closed_form
from certify_node1 import cdf, iv, mid

if not __debug__:
    sys.exit("run without -O: the checks use assert")

HERE = Path(__file__).resolve().parent
iv.dps = 600
mp.mp.dps = 620
PS = ["0", ".08", ".16", ".25", ".36", ".48", ".62", ".8", "1.05", "1.4", "2", "3", "5"]
checked = 0
series_args: list = []
cf_args: list = []


def checked_cdf(x):
    """certify_node1.cdf, after checking the domain of the branch it will take.

    For |mid(x)| < 6 it sums the alternating series with 1001 terms; the first omitted term
    bounds the tail when x^2 < 2002 (terms decrease from n = 1001 on), so require |x| < 40.
    Otherwise it uses the Mills-ratio continued fraction at |x|, which needs |x| > 0 on the
    whole interval, i.e. the interval does not contain 0.
    """
    mm = mid(x)
    if mm in (mp.inf, -mp.inf):
        return cdf(x)
    lo, hi = mp.mpf(x.a), mp.mpf(x.b)
    if abs(mm) < 6:
        assert max(abs(lo), abs(hi)) < 40, ("series argument too large", lo, hi)
        series_args.append(max(abs(lo), abs(hi)))
    else:
        assert lo > 0 or hi < 0, ("continued-fraction argument contains 0", lo, hi)
        cf_args.append(min(abs(lo), abs(hi)))
    return cdf(x)


def strict_approx(x):
    """Lower endpoint, but refuse an interval that contains 0."""
    global checked
    if hasattr(x, "a"):
        lo, hi = mp.mpf(x.a), mp.mpf(x.b)
        if lo <= 0 <= hi:
            raise AssertionError(
                f"branch interval contains 0: [{mp.nstr(lo, 5)}, {mp.nstr(hi, 5)}]"
            )
        checked += 1
        return float(x.a)
    return float(x)


def run() -> None:
    rows = [json.load(open(HERE / "node07_params.json"))] + json.load(
        open(HERE / "band_rows.json")
    )
    ms = [r["m"] for r in rows]
    assert [float(m) for m in ms] == [0.7, 0.85, 1, 1.4, 1.9, 2.5, 3.25, 4.25, 5.5], ms
    total = 0
    for row in rows:
        m = iv.mpf(row["m"])
        a, b, c, d = map(iv.mpf, row["x"])
        ps = row.get("P", PS)
        P = [iv.mpf(p) / m for p in ps] + [None]
        for p, q in zip(P, P[1:]):
            r, t = (
                (1 / p, iv.mpf(-1))
                if q is None
                else ((p + q) / (1 + p * q), (1 - p * q) / (1 + p * q))
            )
            A = r * r / (8 * a * a)
            alpha = (t - c) / (2 * a)
            beta = b / (2 * a)
            gamma = A - d / (2 * a)
            if mp.mpf(beta.a) > 0:
                strict_approx(alpha * alpha + 4 * beta * gamma)
            else:
                assert mp.mpf(beta.b) == 0, "b must be exactly 0 or positive"
                strict_approx(alpha)
            closed_form.closed(r, t, m, a, b, c, d, K=1, ctx=iv, cdf_fn=checked_cdf)
            total += 1
    assert total == 122, total
    print(
        "BRANCH CHECKS PASSED:",
        total,
        "vertices,",
        checked,
        "branch intervals separated from 0;",
        len(series_args),
        "series calls with |x| <=",
        mp.nstr(max(series_args), 6),
        "and",
        len(cf_args),
        "continued-fraction calls with |x| >=",
        mp.nstr(min(cf_args), 6),
    )


if __name__ == "__main__":
    run()
