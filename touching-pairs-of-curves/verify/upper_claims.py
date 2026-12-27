"""Table of forbidden words (Lemma 6.1): the words printed in the paper, checked by two programs that share no code.

Run: python3 -I upper_claims.py        (about one second)
The words are read from the paper's table; both programs must end with no surviving diagram,
agree after every curve, and never hold more than 5 diagrams after a complete curve.
"""
from __future__ import annotations

import re
import sys
from itertools import product
from pathlib import Path

if not __debug__:
    raise SystemExit("run without -O: the checks are assertions")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import forbidden_paths as first
import forbidden_paths_faces as second

TEX = (Path(__file__).resolve().parent.parent / "paper" / "touching.tex").read_text()


def table4(tex: str) -> dict[int, list[str]]:
    """The rows "$2$ ($0132$) & \\texttt{++++} & ..." of the paper's Table 4."""
    heads = re.findall(r"^type \$\\tau\$ & (.*?)\\\\$", tex, re.M)
    assert heads == ["$uv=00$ & $uv=01$ & $uv=10$ & $uv=11$"], "column order of the printed table"
    rows = re.findall(r"^\$(\d)\$ \(\$(\d{4})\$\) & (.*?)\\\\$", tex, re.M)
    assert {int(t): r for t, r, _ in rows} == second.TYPES, "rotations printed beside the types"
    return {int(t): [c.strip()[len("\\texttt{"):-1].replace("{}", "") for c in cells.split("&")] for t, _, cells in rows}


WORDS = table4(TEX)
assert sorted(WORDS) == [2, 3, 4, 5] and all(len(r) == 4 and set("".join(r)) <= set("+-") for r in WORDS.values())
assert WORDS == first.TABLE == second.TABLE
peak = 0
for t in WORDS:
    for u, v in product((0, 1), repeat=2):
        w = WORDS[t][2 * u + v]
        assert len(set(w[0::2])) == 1 and len(set(w[1::2])) == 1, "signs constant on each parity"
        one, two = first.counts(t, u, v, w), second.run(t, u, v, w)
        alive = [m.__name__ for m, c in ((first, one), (second, two)) if c[-1] != 0]
        assert not alive, f"type {t}, uv={u}{v}, word {w}: diagrams survive in {alive}"
        assert one == two, (t, u, v, w, one, two)
        assert all(c > 0 for c in one[:-1])
        peak = max(peak, *one)
        print(t, u, v, w, *one)
assert peak == 5
print("16 words impossible, two programs agree; at most", peak, "diagrams after a complete curve")
# Control: with the agreement bits ignored, diagrams survive for every type.
for t in WORDS:
    assert second.run(t, 0, 0, WORDS[t][0], compare=False)[-1] > 0
print("control: without the agreement bits every type survives")
