"""Theorem 2, final verdict: every (set, involution) case written by thm2.cpp is closed by at least one method.

Methods: (a) CP-SAT on the whole orbit exact cover with Lemma 3 (progress-thm2, verdict "infeasible");
(b) fixed-block split modulo the centraliser, every residual exhausted by dancing links (progress-split, no "open").
Neither may report a completion. Prints how many cases each method closed and how many both closed.

Usage:  python thm2_verdict.py      (THM2_DIR=<folder> to read another copy of the progress folders)
"""

from __future__ import annotations

import json
import os
from pathlib import Path

# THM2_DIR: data folder (default: this one); the mutation fixtures point it at doctored copies
HERE = Path(os.environ.get("THM2_DIR", Path(__file__).resolve().parent))


def load(d: str) -> dict[int, dict]:
    return {
        r["case"]: r
        for r in (
            json.loads(f.read_text()) for f in sorted((HERE / d).glob("case-*.json"))
        )
    }


def main() -> None:
    n = len((HERE / "thm2_cases.txt").read_text().splitlines())
    assert n == 739
    cp, sp = load("progress-thm2"), load("progress-split")
    assert all(r["verdict"] != "COVER" for r in cp.values()), (
        "CP-SAT found a completion"
    )
    assert all(not r["open"] for r in sp.values()), "a residual was not closed"
    a = {i for i, r in cp.items() if r["verdict"] == "infeasible"}
    b = set(sp)
    missing = sorted(set(range(n)) - a - b)
    assert not missing, f"cases not closed: {missing[:20]}"
    reps = sum(r["reps"] for r in sp.values())
    nodes = sum(r["nodes"] for r in sp.values())
    print(
        f"PASS: {n}/{n} cases closed; CP-SAT {len(a)}, split {len(b)} ({reps:,} residuals, {nodes:,} nodes), "
        f"both {len(a & b)}"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O: the checks are assertions")
    main()
