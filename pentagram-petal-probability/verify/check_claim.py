"""Check that the certificate outputs result22.txt and result26.txt prove the numbers stated in the note.

For each grid: the printed p interval equals [finite sum - errors, finite sum + errors] (rounded outwards), the hex
endpoints are the decimal ones, and the interval proves the stated bounds. Run: python3 check_claim.py
"""
from fractions import Fraction as F
from pathlib import Path
import re

CLAIMS = {22: (F("0.49994333"), F("0.49994764")), 26: (F("0.49994616"), F("0.49994635"))}


def read(L: int) -> tuple[F, F]:
    t = Path(f"result{L}.txt").read_text()
    assert re.search(rf"^L={L} ", t, re.M)
    s = [F(x) for x in re.search(r"finite sum\s+\[([^,]+), ([^\]]+)\]", t).groups()]
    e = [F(x) for x in re.search(r"outer ([^ ]+)\s+inner ([^\s]+)", t).groups()]
    m = re.search(r"^p\s+\[([^,]+), ([^\]]+)\]\s+\[([^,]+), ([^\]]+)\]", t, re.M)
    lo, hi = F(m.group(1)), F(m.group(2))
    hlo, hhi = F(float.fromhex(m.group(3))), F(float.fromhex(m.group(4)))
    assert abs(hlo - lo) < F(1, 10**16) and abs(hhi - hi) < F(1, 10**16)
    slack = F(1, 10**15)
    assert abs(lo - (s[0] - sum(e))) < slack and abs(hi - (s[1] + sum(e))) < slack
    return min(lo, hlo), max(hi, hhi)


for L, (a, b) in CLAIMS.items():
    lo, hi = read(L)
    assert a < lo <= hi < b < F(1, 2), (L, float(lo), float(hi))
    print(f"L={L}: {float(a)} < {float(lo):.17g} <= p <= {float(hi):.17g} < {float(b)} < 1/2")
print("OK: both certificate outputs prove the stated bounds")
