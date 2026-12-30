"""Independent recheck of Theorem 2, stage B: no g-invariant completion for any case written by thm2.cpp.

A case is a set X of three or four pairwise compatible Desarguesian stars (up to GL(7,2)) and an involution g
preserving X, fixing 16 vectors (Lemma 3), up to conjugacy in Stab(X). A g-invariant design containing the stars
of X is an exact cover of the uncovered lines by g-orbits of available planes. Orbits {T, gT} with T, gT sharing a line
are dropped (both would be blocks). Rows: g-orbits of uncovered lines (the constraints for l and gl coincide).
Columns: the remaining plane orbits. Entry 1 if the orbit's planes contain the row's line.

Certificate (Farkas): an integer vector u on rows with (A^T u)_c >= 0 for every column c and sum(u) < 0. Then no
x >= 0 has Ax = 1, since 0 <= x^T A^T u = 1^T u < 0; in particular no exact cover. Found from the least-squares
residual r = Az - 1 (z >= 0 minimising ||Az - 1||^2): A^T r >= 0 and sum r = -||r||^2, so u = r + d*1 with
d = ||r||^2 / (2 * rows) has slack >= 5d on every column and sum -||r||^2/2; u is scaled, rounded and checked in
exact integer arithmetic. Without a certificate, branch on the row with fewest columns (exactly one is used).

Usage:  python thm2_check.py run | status | check        (resumable; progress-thm2/case-NNNN.json)
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROG = HERE / "progress-thm2"


def geometry() -> tuple[list[frozenset[int]], list[tuple[int, ...]], dict, dict]:
    """Lines in enum.cpp's order (pairs a < b), planes from planes.txt, checked against each other."""
    lines: list[frozenset[int]] = []
    lid: dict[frozenset[int], int] = {}
    for a in range(1, 128):
        for b in range(a + 1, 128):
            l = frozenset((a, b, a ^ b))
            if l not in lid:
                lid[l] = len(lines)
                lines.append(l)
    assert len(lines) == 2667
    planes: list[tuple[int, ...]] = []
    for row in (HERE / "planes.txt").read_text().splitlines():
        f = list(map(int, row.split()))
        assert f[0] == len(planes) and len(f) == 8
        planes.append(tuple(f[1:]))
    assert len(planes) == 11811
    pid: dict[frozenset[int], int] = {}
    for t, ls in enumerate(planes):
        pts = frozenset().union(*(lines[l] for l in ls))
        assert len(pts) == 7
        pid[pts] = t
    assert len(pid) == 11811
    return lines, planes, lid, pid


def apply(cols: list[int], v: int) -> int:
    r = 0
    for i in range(7):
        if v >> i & 1:
            r ^= cols[i]
    return r


def build(case: dict, lines, planes, lid, pid, info: dict | None = None) -> tuple[list[list[int]], int]:
    """Columns as lists of row indices; returns (cols, number of rows)."""
    g = case["g"]
    gp = [apply(g, x) for x in range(128)]
    assert (
        all(gp[gp[x]] == x for x in range(128))
        and sum(gp[x] == x for x in range(128)) == 16
    )
    gl = [lid[frozenset(gp[x] for x in l)] for l in lines]
    plane_pts = [frozenset().union(*(lines[l] for l in ls)) for ls in planes]
    gt = [pid[frozenset(gp[x] for x in plane_pts[t])] for t in range(len(planes))]
    pres = case["planes"]
    assert set(gt[t] for t in pres) == set(pres)  # X is g-invariant
    cov = {l for t in pres for l in planes[t]}
    assert len(cov) == 7 * len(pres)  # prescribed planes pairwise share no line
    rest = [l for l in range(2667) if l not in cov]
    rows: dict[int, int] = {}
    nrows = 0
    for l in rest:
        if l not in rows:
            rows[l] = rows[gl[l]] = nrows
            nrows += 1
            if info is not None:
                info.setdefault("row_fixed", []).append(gl[l] == l)
    cols: list[list[int]] = []
    seen: set[int] = set()
    for t in range(len(planes)):
        if t in seen or any(l in cov for l in planes[t]):
            continue
        u = gt[t]
        seen.update((t, u))
        if u != t and set(planes[t]) & set(planes[u]):
            continue  # T and gT share a line: they cannot both be blocks
        rs = sorted({rows[l] for l in planes[t]} | {rows[l] for l in planes[u]})
        cols.append(rs)
        if info is not None:
            info.setdefault("plane", []).append(t)
            info.setdefault("fixed", []).append(u == t)
            info.setdefault("inW", []).append(all(gp[x] == x for x in plane_pts[t]))
    if info is not None:
        info["pres_fixed"] = sum(gt[t] == t for t in pres)
        info["pres_inW"] = sum(all(gp[x] == x for x in plane_pts[t]) for t in pres)
    return cols, nrows


def certify(cols: list[list[int]], rows: list[int], u: dict[int, int]) -> bool:
    return sum(u[r] for r in rows) < 0 and all(sum(u[r] for r in c) >= 0 for c in cols)


def find_cert(
    cols: list[list[int]], rows: list[int], iters: int = 3000, every: int = 25
) -> dict[int, int] | None:
    import numpy as np
    from scipy.sparse import csr_matrix

    if not cols:
        return {r: -1 for r in rows}  # no column: any u < 0 works
    ix = {r: i for i, r in enumerate(rows)}
    ri = [ix[r] for c in cols for r in c]
    ci = [j for j, c in enumerate(cols) for _ in c]
    A = csr_matrix((np.ones(len(ri)), (ri, ci)), shape=(len(rows), len(cols)))
    AT = A.T.tocsr()
    deg = max(len(c) for c in cols) * max(1, int(np.asarray(A.sum(axis=1)).max()))
    step = 1.0 / deg
    one = np.ones(len(rows))
    z = np.zeros(len(cols))
    w = z.copy()
    tk = 1.0
    for it in range(1, iters + 1):
        zn = np.maximum(w - step * (AT @ (A @ w - one)), 0.0)
        tn = (1 + (1 + 4 * tk * tk) ** 0.5) / 2
        w = zn + ((tk - 1) / tn) * (zn - z)
        z, tk = zn, tn
        if it % every == 0:
            r = A @ z - one
            n2 = float(r @ r)
            if n2 < 1e-12:
                continue
            u = r + n2 / (2 * len(rows))
            if float((AT @ u).min()) < 0:
                continue
            sc = 2**40 / max(float(np.abs(u).max()), 1e-300)
            ui = {row: int(round(u[ix[row]] * sc)) for row in rows}
            if certify(cols, rows, ui):
                return ui
    return None


def lp_cert(cols: list[list[int]], rows: list[int]) -> dict[int, int] | None:
    from ortools.linear_solver import pywraplp

    s = pywraplp.Solver.CreateSolver("GLOP")
    u = {r: s.NumVar(-1.0, 1.0, "") for r in rows}
    t = s.NumVar(-s.infinity(), 1.0, "t")
    s.Add(s.Sum(list(u.values())) <= -t)
    for c in cols:
        s.Add(s.Sum([u[r] for r in c]) >= t)
    s.Maximize(t)
    if s.Solve() != pywraplp.Solver.OPTIMAL or t.solution_value() <= 1e-9:
        return None
    for scale in (10**6, 10**9):
        ui = {r: round(v.solution_value() * scale) for r, v in u.items()}
        if certify(cols, rows, ui):
            return ui
    return None


def decide(cols: list[list[int]], rows: list[int], stats: dict, depth: int = 0) -> str:
    """'cert' if every branch is closed by a checked certificate or an uncoverable row; 'COVER' otherwise."""
    stats["nodes"] += 1
    stats["maxdepth"] = max(stats["maxdepth"], depth)
    if not rows:
        return "COVER"
    by: dict[int, list[int]] = {r: [] for r in rows}
    for j, c in enumerate(cols):
        for r in c:
            by[r].append(j)
    if any(not v for v in by.values()):
        stats["empty_row"] += 1
        return "cert"
    if find_cert(cols, rows) is not None:
        stats["certs"] += 1
        return "cert"
    if lp_cert(cols, rows) is not None:
        stats["certs"] += 1
        stats["lp"] += 1
        return "cert"
    r0 = min(rows, key=lambda r: (len(by[r]), r))
    for j in by[r0]:
        cov = set(cols[j])
        nr = [r for r in rows if r not in cov]
        nc = [c for c in cols if not (set(c) & cov)]
        if decide(nc, nr, stats, depth + 1) != "cert":
            return "COVER"
    return "cert"


def load_cases() -> list[dict]:
    cases = []
    for row in (HERE / "thm2_cases.txt").read_text().splitlines():
        head, tail = row.split("|")
        h = list(map(int, head.split()))
        cases.append(
            {"k": h[0], "r": h[1], "g": h[2:9], "planes": list(map(int, tail.split()))}
        )
    return cases


def selftest() -> None:
    # Two disjoint columns covering two rows: an exact cover, so no certificate, and the search must find it.
    assert find_cert([[0], [1]], [0, 1]) is None and lp_cert([[0], [1]], [0, 1]) is None
    assert decide([[0], [1]], [0, 1], new_stats()) == "COVER"
    # Columns {0,1}, {1,2} on rows 0,1,2: no fractional cover; u = (-1, 1, -1) is a certificate, (1, -1, 1) is not.
    assert certify([[0, 1], [1, 2]], [0, 1, 2], {0: -1, 1: 1, 2: -1})
    assert not certify([[0, 1], [1, 2]], [0, 1, 2], {0: 1, 1: -1, 2: 1})
    assert decide([[0, 1], [1, 2]], [0, 1, 2], new_stats()) == "cert"
    # 7-sets on 14 points with the unique exact cover {A, B}; the first branch on row 0 is a decoy.
    syn = [[2, 5, 8, 9, 10, 11, 13], [1, 2, 4, 6, 9, 11, 13], [0, 2, 3, 5, 7, 8, 12],
           [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13]]
    assert decide(syn, list(range(14)), new_stats()) == "COVER"
    print("selftest PASS", flush=True)


def new_stats() -> dict:
    return {"nodes": 0, "maxdepth": 0, "certs": 0, "lp": 0, "empty_row": 0}


def cpsat(cols: list[list[int]], nrows: int, info: dict, seconds: float) -> str:
    """CP-SAT on the orbit exact cover plus Lemma 3: 29 fixed blocks in all, exactly one inside W.
    Returns 'infeasible' (solver proof), 'COVER' (a completion: counterexample) or 'unknown'."""
    from ortools.sat.python import cp_model

    m = cp_model.CpModel()
    x = [m.NewBoolVar("") for _ in cols]
    by: list[list] = [[] for _ in range(nrows)]
    for j, c in enumerate(cols):
        for r in c:
            by[r].append(x[j])
    for r in range(nrows):
        m.AddExactlyOne(by[r])
    m.Add(sum(x[j] for j in range(len(cols)) if info["fixed"][j]) == 29 - info["pres_fixed"])
    m.Add(sum(x[j] for j in range(len(cols)) if info["inW"][j]) == 1 - info["pres_inW"])
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = 1
    sv.parameters.max_time_in_seconds = seconds
    st = sv.Solve(m)
    return {cp_model.INFEASIBLE: "infeasible", cp_model.FEASIBLE: "COVER", cp_model.OPTIMAL: "COVER"}.get(st, "unknown")


def run(seconds: float = 120.0) -> None:
    selftest()
    lines, planes, lid, pid = geometry()
    cases = load_cases()
    PROG.mkdir(exist_ok=True)
    for i, case in enumerate(cases):
        out = PROG / f"case-{i:04d}.json"
        if out.exists():
            continue
        t0 = time.time()
        info: dict = {}
        cols, nrows = build(case, lines, planes, lid, pid, info)
        assert info["pres_fixed"] <= 29 and info["pres_inW"] <= 1
        verdict = cpsat(cols, nrows, info, seconds)
        rec = {"case": i, "k": case["k"], "r": case["r"], "rows": nrows, "cols": len(cols),
               "pres_fixed": info["pres_fixed"], "pres_inW": info["pres_inW"], "verdict": verdict,
               "seconds": round(time.time() - t0, 2)}
        tmp = out.with_suffix(".tmp")
        tmp.write_text(json.dumps(rec))
        tmp.rename(out)
        print(json.dumps(rec), flush=True)
    cover = [r["case"] for r in (json.loads(f.read_text()) for f in sorted(PROG.glob("case-*.json")))
             if r["verdict"] == "COVER"]
    if cover:  # 'unknown' is expected (those cases go to thm2_split.py); a completion is not
        raise SystemExit(f"COVER FOUND: cases {cover[:20]}")


def status() -> None:
    n = len(load_cases())
    rs = [json.loads(f.read_text()) for f in sorted(PROG.glob("case-*.json"))]
    bad = [r["case"] for r in rs if r["verdict"] == "COVER"]
    unk = [r["case"] for r in rs if r["verdict"] == "unknown"]
    secs = sum(r["seconds"] for r in rs)
    print(
        f"done {len(rs)}/{n}; infeasible {sum(r['verdict'] == 'infeasible' for r in rs)}; "
        f"unknown {len(unk)} {unk[:30]}; COVER {bad}; {secs:.0f}s so far"
        + (
            f"; ETA about {secs / len(rs) * (n - len(rs)) / 60:.0f} min"
            if rs and len(rs) < n
            else ""
        )
    )


def check() -> None:
    selftest()
    n = len(load_cases())
    rs = [json.loads(f.read_text()) for f in sorted(PROG.glob("case-*.json"))]
    assert sorted(r["case"] for r in rs) == list(range(n))
    assert all(r["verdict"] == "infeasible" for r in rs)
    print(
        f"PASS: {n}/{n} (set, involution) cases have no invariant completion",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O: the checks are assertions")
    {"run": run, "status": status, "check": check}[
        sys.argv[1] if len(sys.argv) > 1 else "status"
    ]()
