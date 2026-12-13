#!/usr/bin/env python3
"""Independent check of Proposition 5.2 with the Euclidean simulator (Section 5, 'An independent check').

Reads the simulator outputs desync_ph_<h>.txt (columns: stage, count, logd_min, logd_max, spread, overlap) and
first validates each run: the header records beta 0.45 and the rate named by the file, no failure (fail -1),
stages 1..4 complete with F_{j+2} triangles, and no overlap flag. It then asserts that W_3/h is within 0.05 of Q*sqrt(3)/14 and W_4/h within 0.05 of Q*sqrt(3)/(2*sqrt(129)) for integers Q, with
the sets of Q values quoted in the paper. Regenerate an output with: desync_euclid 0.45 <h> 4 > desync_ph_<h>.txt
"""
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
UNIT = {3: math.sqrt(3) / 14, 4: math.sqrt(3) / (2 * math.sqrt(129))}
EXPECTED = {3: {4, 6, 7}, 4: {7, 10, 11, 12}}


def main() -> None:
    files = sorted(HERE.glob("desync_ph_*.txt"))
    assert len(files) == 10, f"{len(files)} outputs, paper says ten rates"
    seen = {3: set(), 4: set()}
    hs = []
    for f in files:
        h = float(f.stem.removeprefix("desync_ph_"))
        hs.append(h)
        text = f.read_text()
        head = text.splitlines()[0].split()
        assert head[1:3] == ["beta", "0.45"] and head[3] == "h", f"{f.name}: header {head}"
        assert float(head[4]) == h, f"{f.name}: header rate {head[4]} is not the rate {h} in the file name"
        assert head[-2:] == ["fail", "-1"], f"{f.name}: the run stopped on a failure"
        data = [r.split() for r in text.splitlines() if r and r[0] != "#"]
        assert [int(r[0]) for r in data] == [1, 2, 3, 4], f"{f.name}: stages {[r[0] for r in data]}"
        assert [int(r[1]) for r in data] == [2, 3, 5, 8], f"{f.name}: triangle counts are not F_(j+2)"
        assert all(r[5] == "0" for r in data), f"{f.name}: a stage overlaps the next"
        rows = {int(r[0]): float(r[4]) for r in data}
        for j in (3, 4):
            q = rows[j] / h / UNIT[j]
            assert abs(q - round(q)) < 0.05, f"h={h} stage {j}: W/h = {q:.4f} units, not near an integer"
            seen[j].add(round(q))
    assert math.isclose(min(hs), 9e-5) and math.isclose(max(hs), 2e-4)
    assert seen == EXPECTED, f"Q values {seen}, paper says {EXPECTED}"
    print(f"OK: stage 3 Q in {sorted(seen[3])}, stage 4 Q in {sorted(seen[4])}, all within 0.05 of an integer")


if __name__ == "__main__":
    main()
