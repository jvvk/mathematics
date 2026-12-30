"""Theorem 2, stage B by exact search: dancing links (dlx.cpp) on each case's orbit matrix from thm2_check.build.

Rows are the g-orbits of uncovered lines; columns are the g-orbits of available planes (pairs sharing a line are
already dropped). Lemma 8 (exactly one block inside W) becomes one extra row covered by every column inside W when
X has no block inside W, and the columns inside W are deleted when it has one. The count of 29 fixed blocks is then
forced: every fixed line lies in a fixed block, C covers 7 of the 91 and every other fixed block covers 3.
A case is closed when dlx exhausts its search space with no exact cover.

Usage:  python thm2_dlx.py run | status | check         (resumable; progress-dlx/case-NNNN.json)
"""

from __future__ import annotations

import itertools
import json
import os
import subprocess
import sys
import time
from pathlib import Path

from thm2_check import HERE, build, geometry, load_cases

PROG = HERE / "progress-dlx"
BIN = Path(os.environ.get("DLX_BIN", HERE / "dlx"))  # DLX_BIN: a mutated build, for mutation testing


def dlx(
    cols: list[list[int]], nrows: int, limit: int = 1, timeout: float | None = None
) -> dict:
    text = (
        f"{nrows} {len(cols)}\n"
        + "\n".join(f"{len(c)} " + " ".join(map(str, c)) for c in cols)
        + "\n"
    )
    out = subprocess.run(
        [str(BIN), str(limit)],
        input=text,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=True,
    ).stdout.split()
    assert out[0] == "covers" and out[2] == "nodes" and out[4] == "complete", out
    return {"covers": int(out[1]), "nodes": int(out[3]), "complete": out[5] == "1"}


def matrix(case: dict, geo) -> tuple[list[list[int]], int, dict]:
    info: dict = {}
    cols, nrows = build(case, *geo, info)
    if info["pres_inW"] == 1:
        keep = [j for j in range(len(cols)) if not info["inW"][j]]
        cols = [cols[j] for j in keep]
    else:
        assert info["pres_inW"] == 0
        cols = [c + [nrows] if info["inW"][j] else c for j, c in enumerate(cols)]
        nrows += 1
    return cols, nrows, info


def selftest() -> None:
    # Steiner triple systems on 7 points: exact covers of the 21 pairs by the 35 triples. There are 30 (7!/168).
    pairs = {p: i for i, p in enumerate(itertools.combinations(range(7), 2))}
    tri = [
        [pairs[p] for p in itertools.combinations(t, 2)]
        for t in itertools.combinations(range(7), 3)
    ]
    assert dlx(tri, 21, 0) == {
        "covers": 30,
        "nodes": dlx(tri, 21, 0)["nodes"],
        "complete": True,
    }
    # On 9 points there are 840 (9!/432).
    pairs9 = {p: i for i, p in enumerate(itertools.combinations(range(9), 2))}
    tri9 = [
        [pairs9[p] for p in itertools.combinations(t, 2)]
        for t in itertools.combinations(range(9), 3)
    ]
    assert dlx(tri9, 36, 0)["covers"] == 840
    # No STS on 8 points (8 is not 1 or 3 mod 6): the search must exhaust and find none.
    pairs8 = {p: i for i, p in enumerate(itertools.combinations(range(8), 2))}
    tri8 = [
        [pairs8[p] for p in itertools.combinations(t, 2)]
        for t in itertools.combinations(range(8), 3)
    ]
    r = dlx(tri8, 28, 1)
    assert r["covers"] == 0 and r["complete"]
    # Decoy instance from thm2_check: unique cover {A, B} behind a first-branch decoy.
    syn = [
        [2, 5, 8, 9, 10, 11, 13],
        [1, 2, 4, 6, 9, 11, 13],
        [0, 2, 3, 5, 7, 8, 12],
        [0, 1, 2, 3, 4, 5, 6],
        [7, 8, 9, 10, 11, 12, 13],
    ]
    assert dlx(syn, 14, 0)["covers"] == 1
    # A row no column covers: no exact cover, and the last row must be required like every other.
    assert dlx([[0, 1], [1]], 3, 0) == {"covers": 0, "nodes": 1, "complete": True}
    print("selftest PASS", flush=True)


def run() -> None:
    selftest()
    geo = geometry()
    cases = load_cases()
    PROG.mkdir(exist_ok=True)
    for i, case in enumerate(cases):
        out = PROG / f"case-{i:04d}.json"
        if out.exists():
            continue
        t0 = time.time()
        cols, nrows, info = matrix(case, geo)
        r = dlx(cols, nrows, 1)
        rec = {
            "case": i,
            "k": case["k"],
            "r": case["r"],
            "rows": nrows,
            "cols": len(cols),
            "pres_inW": info["pres_inW"],
            **r,
            "seconds": round(time.time() - t0, 2),
        }
        tmp = out.with_suffix(".tmp")
        tmp.write_text(json.dumps(rec))
        tmp.rename(out)
        print(json.dumps(rec), flush=True)
    bad = [r["case"] for r in (json.loads(f.read_text()) for f in sorted(PROG.glob("case-*.json")))
           if r["covers"] or not r["complete"]]
    if bad:
        raise SystemExit(f"NOT CLOSED: cases {bad[:20]}")


def records() -> list[dict]:
    return [json.loads(f.read_text()) for f in sorted(PROG.glob("case-*.json"))]


def status() -> None:
    n = len(load_cases())
    rs = records()
    bad = [r["case"] for r in rs if r["covers"] or not r["complete"]]
    secs = sum(r["seconds"] for r in rs)
    nodes = sum(r["nodes"] for r in rs)
    eta = (
        f"; ETA about {secs / len(rs) * (n - len(rs)) / 60:.0f} min"
        if rs and len(rs) < n
        else ""
    )
    print(
        f"done {len(rs)}/{n}; closed {len(rs) - len(bad)}; NOT closed {bad}; {nodes:,} nodes; {secs:.0f}s{eta}"
    )


def check() -> None:
    selftest()
    n = len(load_cases())
    rs = records()
    assert sorted(r["case"] for r in rs) == list(range(n))
    assert all(r["covers"] == 0 and r["complete"] for r in rs)
    print(
        f"PASS: {n}/{n} (set, involution) cases have no invariant completion "
        f"({sum(r['nodes'] for r in rs):,} search nodes)",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O: the checks are assertions")
    {"run": run, "status": status, "check": check}[
        sys.argv[1] if len(sys.argv) > 1 else "status"
    ]()
