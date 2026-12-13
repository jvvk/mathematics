#!/usr/bin/env python3
"""Assert the stage-order contradiction from a pair of certificate outputs.

    check_cert.py depth|Y <high.txt> <low.txt> <earlier_stage> <cutoff> [<log10 of the fresh allowance B>]

Exit 0 only if both runs report bad 0, a positive rhombus margin, a positive rectangle slack, nonempty
forced sets for both stages, and a later-stage triangle forced strictly lower than an earlier-stage one
after the stated tolerances (relative 2e-5 on depths; 0.011 absolute on Y, per drift.md Part II).
Also asserts that both compared triangles lie strictly above the cutoff used in the counting argument:
depth greater than <cutoff> (depth runs), or Y less than <cutoff> (Y runs), after the same tolerances.
With the sixth argument, also asserts that the largest angular error, maxerr * 2^shift * B, is at least a
thousand times smaller than the smallest rhombus margin and than 0.004, the slack of the flag thresholds.
"""
import math
import re
import sys


def parse(path: str) -> tuple[dict[str, float], dict[int, tuple[int, float, float]]]:
    txt = open(path).read()
    m = re.search(r"(?:shift (\d+) )?maxerr (\S+) margin (\S+) boxmin (\S+) guards (\d+) bad (\d+)", txt)
    assert m, f"{path}: no summary line"
    summ = dict(shift=int(m[1] or 0), maxerr=float(m[2]), margin=float(m[3]), boxmin=float(m[4]),
                guards=int(m[5]), bad=int(m[6]))
    forced = {int(a): (int(b), float(c), float(d))
              for a, b, c, d in re.findall(r"forced stage (\d+) count (\d+) (?:depth|Y) (\S+) (\S+)", txt)}
    return summ, forced


def main() -> None:
    kind, hi, lo, j, cut = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), float(sys.argv[5])
    sh, fh = parse(hi)
    sl, fl = parse(lo)
    for name, s in (("high", sh), ("low", sl)):
        assert s["bad"] == 0, f"{name}: {s['bad']} failed rectangle tests"
        assert s["margin"] > 1e-12, f"{name}: rhombus margin {s['margin']}"
        assert s["boxmin"] > 1e-6, f"{name}: rectangle slack {s['boxmin']}"
        assert s["guards"] > 0, f"{name}: no guards"
        if len(sys.argv) > 6:
            log_err = math.log10(s["maxerr"]) + s["shift"] * math.log10(2) + float(sys.argv[6])
            assert log_err < min(math.log10(s["margin"]), math.log10(0.004)) - 3, \
                f"{name}: error bound 1e{log_err:.1f} not below margin {s['margin']}"
    assert j in fh and fh[j][0] > 0, f"no forced triangle of stage {j} in the high run"
    assert j + 1 in fl and fl[j + 1][0] > 0, f"no forced triangle of stage {j + 1} in the low run"
    if kind == "depth":   # depth decreases with height: earlier-stage triangle higher = smaller depth
        early, late = fh[j][1] * (1 + 2e-5), fl[j + 1][2] * (1 - 2e-5)
        assert early < late, f"no inversion: stage {j} depth {fh[j][1]} vs stage {j+1} depth {fl[j+1][2]}"
        assert fh[j][1] * (1 - 2e-5) > cut and fl[j + 1][2] * (1 - 2e-5) > cut, f"target below cutoff {cut}"
    else:                 # Y increases with height
        early, late = fh[j][2] - 0.011, fl[j + 1][1] + 0.011
        assert early > late, f"no inversion: stage {j} Y {fh[j][2]} vs stage {j+1} Y {fl[j+1][1]}"
        assert fh[j][2] + 0.011 < cut and fl[j + 1][1] + 0.011 < cut, f"target above Y cutoff {cut}"
    print(f"OK: stage {j + 1} triangle forced below a stage {j} triangle ({kind})")


if __name__ == "__main__":
    main()
