"""Theorem 2, final verdict: every (set, involution) case written by thm2.cpp is closed by at least one method.

Methods: (a) CP-SAT on the whole orbit exact cover with Lemma 8 (progress-thm2, verdict "infeasible");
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
    """Records keyed by case; each file name must match its record's case (so no case can appear twice)."""
    out: dict[int, dict] = {}
    for f in sorted((HERE / d).glob("case-*.json")):
        r = json.loads(f.read_text())
        assert f.name == f"case-{r['case']:04d}.json", f"{d}/{f.name} holds case {r['case']}"
        out[r["case"]] = r
    return out


def main() -> None:
    n = len((HERE / "thm2_cases.txt").read_text().splitlines())
    assert n == 739
    cases = [tuple(map(int, ln.split()[:2])) for ln in (HERE / "thm2_cases.txt").read_text().splitlines()]
    cp, sp = load("progress-thm2"), load("progress-split")
    # bind each record to its case: file name, index and the case's (k, r) must agree
    for d, recs in (("progress-thm2", cp), ("progress-split", sp)):
        for i, r in recs.items():
            assert (HERE / d / f"case-{i:04d}.json").exists() and 0 <= i < n, (d, i)
            assert (r["k"], r["r"]) == cases[i], f"{d} case {i}: record (k, r) differs from thm2_cases.txt"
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
