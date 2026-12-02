"""Lemma 3.2 check: C_m Q'_lam(t) is Q'(t)-positive, using eng.Cm (raising operators + straightening; shares no code
with lead_r4/ or codex_r4/). Cases: every partition lam with |lam| <= 7 and every m with -|lam| <= m <= 4.
Run from verify/:  python3 -I fable_r3/cm_positive.py     (exit 1 and VALIDATION FAILED on any negative coefficient)
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import eng  # noqa: E402


def parts(n: int, mx: int | None = None):
    mx = n if mx is None else mx
    if n == 0:
        yield ()
        return
    for f in range(min(n, mx), 0, -1):
        for r in parts(n - f, f):
            yield (f,) + r


def main() -> int:
    cases = bad = 0
    for n in range(0, 8):
        for lam in parts(n):
            for m in range(-n, 5):
                cases += 1
                if eng.neg(eng.Cm(m, lam)):
                    bad += 1
                    print("NEGATIVE", m, lam)
    print(f"C_m cases {cases} negative {bad}")
    if bad:
        print("VALIDATION FAILED")
        return 1
    print("ALL C_m CHECKS PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
