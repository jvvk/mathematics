#!/usr/bin/env python3
"""Run phase_bound.py and assert Table 1 and the Q values used in Theorem C. Exits nonzero on failure.

The range Q is recomputed here from each printed word (walk +m at U, -n at D, range over positions just
before U steps), independently of phase_bound.py's own count.
"""
import subprocess
import sys
from pathlib import Path

COUNTS = {1: (1, 2), 2: (2, 3), 3: (3, 5), 4: (5, 8)}
EXPECTED = {
    (5000, 1): ("DUU", 1), (5000, 2): ("UDUUD", 2), (5000, 3): ("UDUUDUDU", 4),
    (5000, 4): ("UDUUDUDUUDUUD", 7),
    (10000, 1): ("DUU", 1), (10000, 2): ("UDUDU", 2), (10000, 3): ("UUDDUUUD", 7),
    (10000, 4): ("UDUDUUDUDUUDU", 7),
}


def walk_range(word: str, m: int, n: int) -> int:
    pos, pre = 0, []
    for c in word:
        if c == "U":
            pre.append(pos)
        pos += m if c == "U" else -n
    assert pos == 0, f"word {word} does not close for counts {(m, n)}"
    return max(pre) - min(pre)


def main() -> None:
    script = Path(__file__).with_name("phase_bound.py")
    run = subprocess.run([sys.executable, "-I", str(script)], capture_output=True, text=True)
    if run.returncode != 0:  # pass the child's own assertion through; any other failure is not a verdict
        tail = run.stderr.strip().splitlines()[-3:]
        if any(t.startswith("AssertionError") for t in tail):
            raise AssertionError(f"phase_bound.py assertion failed: {' | '.join(tail)}")
        raise RuntimeError(f"phase_bound.py exited {run.returncode}: {' | '.join(tail)}")
    out = run.stdout
    seen = {}
    for line in out.splitlines():
        target, stage, _interval, word, q = line.split()
        seen[(int(target), int(stage))] = (word, int(q))
    assert seen == EXPECTED, f"phase_bound.py output differs from Table 1: {seen}"
    for (target, stage), (word, q) in seen.items():
        m, n = COUNTS[stage]
        assert sorted(word) == sorted("D" * m + "U" * n), f"{word}: wrong letter counts for stage {stage}"
        assert walk_range(word, m, n) == q, f"{word}: walk range {walk_range(word, m, n)} != {q}"
    # limits of Theorem C: W_j/h -> Q sqrt3 / (2 T), T = |sum| at hinge 2pi/3 = sqrt(m^2 + n^2 + mn)
    import math
    T3, T4 = math.sqrt(9 + 25 + 15), math.sqrt(25 + 64 + 40)
    assert abs(T3 - 7) < 1e-12
    lim = sorted(seen[(t, 3)][1] * math.sqrt(3) / (2 * T3) for t in (5000, 10000))
    assert abs(lim[0] - 2 * math.sqrt(3) / 7) < 1e-12 and abs(lim[1] - math.sqrt(3) / 2) < 1e-12
    w4 = seen[(10000, 4)][1] * math.sqrt(3) / (2 * T4)
    assert abs(w4 - 7 * math.sqrt(3) / (2 * math.sqrt(129))) < 1e-12 and w4 < math.sqrt(3) / 2
    print("OK: Table 1 words, and Q = 4, 7 at stage 3 and Q = 7 at stage 4, reproduced")


if __name__ == "__main__":
    main()
