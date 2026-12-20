"""Independent recheck of Theorem 1.2(2): the ceiling 3.5543206 on Du's tree (gate J4).

Shares no code with lower/ (Codex). Uses the model functions of lower_recheck.py (Claude's).
For the 51-leaf law in lower/obstruction.csv, with every continuation charge raised to 3.41,
maximise x^T C_beta x over all prefix plans beta. The value is linear in beta and the plans form
a polytope whose vertices are antichains of nonempty proper prefixes, so the maximum is a
recursion over the tree: at a prefix u, either stop on the event that both histories share u
(paying f_u times the squared mass below u), or split into the children of u and pay the
terminal cost F for pairs that separate at u. The root cannot stop; a leaf always stops (F(u,u) = f_u).

Usage: python3 -I limits_recheck.py DU_ZIP
"""

from __future__ import annotations

import csv
import sys
from fractions import Fraction as Fr
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))  # -I drops the script folder
from lower_recheck import F_slow, M, load  # noqa: E402

HERE = Path(__file__).resolve().parent
CHARGE = Fr(341, 100)  # an upper bound on every rho_k (paper, proof of Theorem 1.2(2))


def f18(p: str) -> Fr:
    """18 * f_p with charge 3.41 in every state."""
    state = elapsed = 0
    for c in p:
        elapsed += M[state]
        state = max(state, int(c))
    return elapsed + M[state] * CHARGE


def main(archive: str) -> None:
    leaves, _, _ = load(archive)
    tree = set(leaves)
    with (HERE / "lower" / "obstruction.csv").open() as f:
        law = {w: int(k) for w, k in csv.reader(f)}
    assert len(law) == 51 and set(law) <= tree and min(law.values()) > 0
    words = sorted(law)

    def best(u: str, group: list[str]) -> Fr:
        mass = sum(law[w] for w in group)
        if group == [u]:
            return f18(u) * mass * mass  # leaf: F(u, u) = f_u
        assert all(w.startswith(u) and w != u for w in group)
        kids: dict[str, list[str]] = {}
        for w in group:
            kids.setdefault(w[len(u)], []).append(w)
        split = sum(best(u + c, g) for c, g in kids.items())
        for c1, g1 in kids.items():
            for c2, g2 in kids.items():
                if c1 != c2:
                    split += sum(law[a] * law[b] * F_slow(a, b) for a in g1 for b in g2)
        if u == "":
            return split
        return max(split, f18(u) * mass * mass)

    total = sum(law.values())
    V = best("", words) / (18 * total * total)
    days = 1 + Fr(3, 4) * V
    print("Theorem 1.2(2) ceiling:", days, float(days))
    assert days == Fr(14217282816732688403, 4000000160000001600)
    assert days < Fr(35543206, 10**7)


if __name__ == "__main__":
    main(sys.argv[1])
