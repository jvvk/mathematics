"""Python checker for streamed text certificates (as written by gen.c).

    python3 -I verify_stream.py a b cert.txt        exit 0 = VERIFIED, exit 1 = REJECTED (reason printed)

The root polynomial and the binomial split are Codex's original functions (finite_proof.root, finite_proof.split),
which share no code with the C generator gen.c. Every certificate validation here is an explicit check that exits
nonzero. finite_proof.root still contains an internal sanity assert (N_kl >= h_kl), so both this script and
finite_proof.py refuse to run under `python -O`, where asserts would be skipped.

Certificate format (pre-order): "N" | "F m" followed by m lines "p r mass" | "S j" followed by its children.
"""

import sys
from collections import defaultdict
from pathlib import Path

if sys.flags.optimize:
    print("REJECTED: refusing to run with python -O (finite_proof.root uses assert)")
    sys.exit(2)

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.setrecursionlimit(100000)
import finite_proof as fp

stats = {"nodes": 0, "N": 0, "F": 0, "S": 0, "triples": 0}


class Reject(Exception):
    pass


def need(cond: bool, why: str) -> None:
    if not cond:
        raise Reject(why)


def check_flow(terms: list, triples: list) -> None:
    """Cancellation leaf: every negative term absorbed exactly by coordinatewise-larger positive terms."""
    used: dict[int, int] = defaultdict(int)
    received: dict[int, int] = defaultdict(int)
    for p, r, mass in triples:
        need(0 <= p < len(terms) and 0 <= r < len(terms), "index out of range")
        need(mass > 0, "nonpositive mass")
        (ep, cp), (er, cr) = terms[p], terms[r]
        need(cp > 0 and cr < 0, "wrong signs in triple")
        need(
            len(ep) == len(er) and all(x >= y for x, y in zip(ep, er)),
            "positive term does not dominate",
        )
        used[p] += mass
        received[r] += mass
    for i, (_, c) in enumerate(terms):
        if c > 0:
            need(used[i] <= c, "positive term over-used")
        if c < 0:
            need(received[i] == -c, "negative term not exactly cancelled")


def verify(lines, terms: list, variables: list) -> None:
    stats["nodes"] += 1
    line = next(lines, None)
    need(line is not None, "truncated certificate")
    tok = line.split()
    if tok == ["N"]:
        need(all(c >= 0 for _, c in terms), "N node with negative coefficient")
        stats["N"] += 1
    elif tok[0] == "F" and len(tok) == 2:
        m = int(tok[1])
        triples = []
        for _ in range(m):
            row = next(lines, None)
            need(row is not None, "truncated flow")
            parts = row.split()
            need(len(parts) == 3, "malformed triple")
            triples.append(tuple(int(x) for x in parts))
        check_flow(terms, triples)
        stats["F"] += 1
        stats["triples"] += m
    elif tok[0] == "S" and len(tok) == 2:
        orig = int(tok[1])
        need(orig in variables, "split on a variable already removed or out of range")
        j = variables.index(orig)
        mx = max((ns[j] for ns, _ in terms), default=0)
        for k in range(mx + 1):
            verify(lines, fp.split(terms, j, k), variables[:j] + variables[j + 1 :])
        stats["S"] += 1
    else:
        raise Reject(f"bad node {tok}")


def main() -> int:
    a, b, path = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    if not (a > b >= 2):
        print("REJECTED: need a > b >= 2")
        return 1
    terms = fp.root(a, b)
    variables = list(range((a + b - 1) ** 2))
    try:
        with open(path) as f:
            lines = (ln for ln in f if ln.strip())
            verify(lines, terms, variables)
            need(next(lines, None) is None, "trailing data")
    except Reject as e:
        print(f"REJECTED: {e}")
        return 1
    print(f"VERIFIED (python): all coefficients of G_({a},{b}) are nonnegative")
    print(stats)
    return 0


if __name__ == "__main__":
    sys.exit(main())
