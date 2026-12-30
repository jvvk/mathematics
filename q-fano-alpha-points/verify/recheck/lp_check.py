"""Independent recheck of Section 4 of the q-Fano report (no five alpha-points with a completion).

For each of the 35,739 representative five-star sets (reps_planes.txt, written by enum.cpp after it proved the
list complete and irredundant), build the residual exact-cover instance: lines not covered by the prescribed
planes (95 to 101), and the planes all of whose lines are uncovered. Then look for an integer vector y on the residual lines with

    L * sum_{l in T} y_l > 7 * sum_l y_l      for every available plane T        (Lemma 6, Lean: no_exactCover_of_certificate)

by projected accelerated gradient on min ||Mz - 1||^2, z >= 0 (M = residual line-by-plane incidence). At the optimum
y = Mz - 1 has y(T) = (M^T(Mz - 1))_T >= 0 for every available T and S = sum y = -||y||^2 < 0 unless a fractional
cover exists, so y satisfies (1). Iterates are rounded to integers every 25 steps and (1) is checked in exact
integer arithmetic; nothing about the optimiser is trusted. If 2,000 steps fail, an LP (GLOP) is tried.
If no certificate is found the node branches on the residual line with fewest available planes (exactly one of them
is in any completion) and each branch is decided the same way; past depth MAX_DEPTH, CP-SAT decides the exact cover.
Any completion found is reported as a COUNTEREXAMPLE to Theorem 1.

Usage:  python lp_check.py run [--chunk 500] | check | status | deep <rep>
        python lp_check.py run [--chunk 500]     (resumable; one JSON line per representative in progress/)
        python lp_check.py status
Run single-core: nice -n 15 timeout ... python lp_check.py run
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROG = HERE / "progress"
MAX_DEPTH = 3
SCALE = 10**6


def load() -> tuple[list[tuple[int, ...]], list[list[int]]]:
    planes: list[tuple[int, ...]] = []
    for line in (HERE / "planes.txt").read_text().splitlines():
        f = list(map(int, line.split()))
        assert f[0] == len(planes) and len(f) == 8
        planes.append(tuple(f[1:]))
    assert len(planes) == 11811
    reps = [
        list(map(int, l.split()))
        for l in (HERE / "reps_planes.txt").read_text().splitlines()
    ]
    assert len(reps) == 35739
    return planes, reps


def certify(
    lines: list[int], avail: list[int], planes: list[tuple[int, ...]], y: dict[int, int]
) -> bool:
    """Exact check of Lemma 6's hypothesis."""
    L = len(lines)
    S = sum(y[l] for l in lines)
    return all(L * sum(y[l] for l in planes[t]) > 7 * S for t in avail)


def grad_cert(
    lines: list[int], avail: list[int], planes, iters: int = 2000, every: int = 25
) -> dict[int, int] | None:
    import numpy as np
    from scipy.sparse import csr_matrix

    if not avail:
        return None
    ix = {l: i for i, l in enumerate(lines)}
    cols = np.array([ix[l] for p in avail for l in planes[p]])
    rows = np.repeat(np.arange(len(avail)), 7)
    M = csr_matrix((np.ones(len(cols)), (cols, rows)), shape=(len(lines), len(avail)))
    MT = M.T.tocsr()
    step = 1.0 / 217.0  # ||M||^2 <= (max plane size 7) * (max planes on a line 31)
    one = np.ones(len(lines))
    z = np.zeros(len(avail))
    w = z.copy()
    tk = 1.0
    for it in range(1, iters + 1):
        zn = np.maximum(w - step * (MT @ (M @ w - one)), 0.0)
        tn = (1 + (1 + 4 * tk * tk) ** 0.5) / 2
        w = zn + ((tk - 1) / tn) * (zn - z)
        z, tk = zn, tn
        if it % every == 0:
            y = M @ z - one
            if not len(lines) * float((MT @ y).min()) > 7 * float(
                y.sum()
            ):  # float prefilter only
                continue
            sc = 2**30 / max(float(np.abs(y).max()), 1e-300)
            yi = {l: int(round(y[ix[l]] * sc)) for l in lines}
            if certify(lines, avail, planes, yi):
                return yi
    return None


def lp_cert(lines: list[int], avail: list[int], planes) -> dict[int, int] | None:
    from ortools.linear_solver import pywraplp

    if not avail:
        return {
            l: 0 for l in lines
        }  # 0 > 0 is never needed: no plane, so (1) holds vacuously
    # (1) is unchanged by y -> y + c (both sides move by 7Lc), so the LP fixes S = 0: then (1) reads y(T) > 0.
    s = pywraplp.Solver.CreateSolver("GLOP")
    y = {l: s.NumVar(-1.0, 1.0, "") for l in lines}
    t = s.NumVar(-s.infinity(), 1.0, "t")
    s.Add(s.Sum(list(y.values())) == 0)
    for p in avail:
        s.Add(
            y[planes[p][0]]
            + y[planes[p][1]]
            + y[planes[p][2]]
            + y[planes[p][3]]
            + y[planes[p][4]]
            + y[planes[p][5]]
            + y[planes[p][6]]
            >= t
        )
    s.Maximize(t)
    if s.Solve() != pywraplp.Solver.OPTIMAL or t.solution_value() <= 1e-9:
        return None
    for scale in (SCALE, SCALE * 1000):
        yi = {l: round(v.solution_value() * scale) for l, v in y.items()}
        if certify(lines, avail, planes, yi):
            return yi
    return None


def cpsat_cover(lines: list[int], avail: list[int], planes) -> bool | None:
    """True if an exact cover exists, False if proved none, None if undecided."""
    from ortools.sat.python import cp_model

    m = cp_model.CpModel()
    x = {p: m.NewBoolVar("") for p in avail}
    by: dict[int, list[int]] = {l: [] for l in lines}
    for p in avail:
        for l in planes[p]:
            by[l].append(p)
    for l in lines:
        m.AddExactlyOne([x[p] for p in by[l]])
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = 1
    sv.parameters.max_time_in_seconds = 1800
    r = sv.Solve(m)
    if r == cp_model.INFEASIBLE:
        return False
    if r in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        return True
    return None


def decide(lines: list[int], avail: list[int], planes, depth: int, stats: dict) -> str:
    """'cert' if every branch has a certificate (or CP-SAT infeasibility); 'COVER' / 'UNDECIDED' otherwise."""
    if not lines:
        return "COVER"
    lset = set(lines)
    by: dict[int, list[int]] = {l: [] for l in lines}
    for p in avail:
        for l in planes[p]:
            by[l].append(p)
    if any(not v for v in by.values()):
        stats["empty_line"] += 1
        return "cert"  # a line with no available plane: no cover (also a valid Lemma 6 certificate, y = indicator)
    if grad_cert(lines, avail, planes) is not None:
        stats["certs"] += 1
        return "cert"
    if lp_cert(lines, avail, planes) is not None:
        stats["certs"] += 1
        stats["lp"] += 1
        return "cert"
    if depth >= MAX_DEPTH:
        r = cpsat_cover(lines, avail, planes)
        stats["cpsat"] += 1
        return {False: "cert", True: "COVER", None: "UNDECIDED"}[r]
    stats["splits"] += 1
    l0 = min(lines, key=lambda l: (len(by[l]), l))
    for p in by[l0]:
        cov = set(planes[p])
        nl = [l for l in lines if l not in cov]
        na = [q for q in avail if q != p and not (set(planes[q]) & cov)]
        r = decide(nl, na, planes, depth + 1, stats)
        if r != "cert":
            return r
    return "cert"


def residual(pres: list[int], planes) -> tuple[list[int], list[int]]:
    assert 95 <= len(pres) <= 101  # 105 - sum_B (m_B - 1), m_B = centers in block B
    cov: set[int] = set()
    for p in pres:
        cov.update(planes[p])
    assert len(cov) == 7 * len(pres)  # prescribed blocks pairwise share no line
    lines = [l for l in range(2667) if l not in cov]
    avail = [p for p in range(11811) if not (set(planes[p]) & cov)]
    return lines, avail


def new_stats() -> dict:
    return {"certs": 0, "lp": 0, "splits": 0, "cpsat": 0, "empty_line": 0}


def selftest(planes) -> None:
    """Instances with known answers: the certifier and the search must get each one right."""
    # (a) All lines, all planes: z = 1/31 is a fractional cover, so no Lemma 6 certificate exists.
    allL, allP = list(range(2667)), list(range(11811))
    assert not certify(allL, allP, planes, {l: 0 for l in allL})
    assert not certify(allL, allP, planes, {l: 1 for l in allL})
    assert grad_cert(allL, allP, planes) is None
    # (b) One plane alone: its 7 lines are exactly covered by it, so the search must answer COVER.
    T = planes[0]
    assert decide(list(T), [0], planes, 0, new_stats()) == "COVER"
    # (c) Synthetic 7-sets on 14 points, unique exact cover {A, B}; the first branch on line 0 is a decoy.
    syn = [
        (2, 5, 8, 9, 10, 11, 13),
        (1, 2, 4, 6, 9, 11, 13),
        (0, 2, 3, 5, 7, 8, 12),
        (0, 1, 2, 3, 4, 5, 6),
        (7, 8, 9, 10, 11, 12, 13),
    ]
    assert lp_cert(list(range(14)), list(range(5)), syn) is None
    assert decide(list(range(14)), list(range(5)), syn, 0, new_stats()) == "COVER"
    # (d) Two planes sharing a line, nothing else available: no exact cover.
    q = next(i for i in range(1, 11811) if len(set(planes[i]) & set(T)) == 1)
    U = sorted(set(T) | set(planes[q]))
    assert cpsat_cover(U, [0, q], planes) is False
    assert cpsat_cover(list(T), [0], planes) is True
    assert decide(U, [0, q], planes, 0, new_stats()) == "cert"
    print("selftest PASS", flush=True)


def check(sample: int = 20) -> None:
    """Exit 0 only if the self-test passes, every representative is structurally valid, a fresh sample is
    re-decided as excluded, and the progress files record all 35,739 representatives as excluded."""
    planes, reps = load()
    selftest(planes)
    for pres in reps:
        residual(pres, planes)
    print("structure PASS: 35739 residual instances", flush=True)
    for r in range(sample):
        assert decide(*residual(reps[r], planes), planes, 0, new_stats()) == "cert", r
    print(f"fresh sample PASS: reps 0..{sample - 1}", flush=True)
    rows = [
        json.loads(l)
        for f in sorted(PROG.glob("chunk-*.jsonl"))
        for l in f.read_text().splitlines()
    ]
    assert sorted(x["rep"] for x in rows) == list(range(35739))
    assert all(x["verdict"] == "cert" for x in rows)
    # a CP-SAT leaf is not a certificate: every case that used one is re-decided here with branching only, and the
    # fresh result must equal the shipped deep record
    for x in rows:
        if x["cpsat"]:
            d = json.loads((HERE / f"rep{x['rep']}-deep.json").read_text())
            assert deep_decide(x["rep"], planes, reps) == d, x["rep"]
            print(f"deep rerun PASS: rep {x['rep']} ({d['nodes']} nodes, no CP-SAT)", flush=True)
    print("PASS: 35739/35739 representatives excluded (CP-SAT leaves replaced by branching-only reruns)", flush=True)


def deep_decide(rep: int, planes, reps) -> dict:
    """Decide one case with branching only (no depth limit, so no CP-SAT leaf). nodes counts every node of the
    search tree, the root included: each is a split, a certificate or a line with no available plane."""
    global MAX_DEPTH
    saved, MAX_DEPTH = MAX_DEPTH, 10**9
    try:
        st = new_stats()
        verdict = decide(*residual(reps[rep], planes), planes, 0, st)
    finally:
        MAX_DEPTH = saved
    assert verdict == "cert" and st["cpsat"] == 0, (verdict, st)
    return {"rep": rep, "verdict": verdict, "nodes": st["splits"] + st["certs"] + st["empty_line"], **st}


def deep(rep: int) -> None:
    """Write rep<N>-deep.json from deep_decide."""
    planes, reps = load()
    rec = deep_decide(rep, planes, reps)
    (HERE / f"rep{rep}-deep.json").write_text(json.dumps(rec) + "\n")
    print(json.dumps(rec), flush=True)


def run(chunk: int) -> None:
    planes, reps = load()
    selftest(planes)
    PROG.mkdir(exist_ok=True)
    for c0 in range(0, len(reps), chunk):
        out = PROG / f"chunk-{c0:05d}.jsonl"
        if out.exists() and len(out.read_text().splitlines()) == min(
            chunk, len(reps) - c0
        ):
            continue
        rows = []
        t0 = time.time()
        for r in range(c0, min(c0 + chunk, len(reps))):
            lines, avail = residual(reps[r], planes)
            stats = new_stats()
            verdict = decide(lines, avail, planes, 0, stats)
            rows.append(
                {
                    "rep": r,
                    "verdict": verdict,
                    "L": len(lines),
                    "avail": len(avail),
                    **stats,
                }
            )
            if verdict != "cert":
                print(f"rep {r}: {verdict}", flush=True)
        tmp = out.with_suffix(".tmp")
        tmp.write_text("".join(json.dumps(x) + "\n" for x in rows))
        tmp.rename(out)
        print(f"chunk {c0}: {len(rows)} reps in {time.time() - t0:.0f}s", flush=True)
    bad = [
        x["rep"]
        for f in sorted(PROG.glob("chunk-*.jsonl"))
        for x in map(json.loads, f.read_text().splitlines())
        if x["verdict"] != "cert"
    ]
    if bad:
        raise SystemExit(f"NOT EXCLUDED: reps {bad[:20]}")


def status() -> None:
    rows = [
        json.loads(l)
        for f in sorted(PROG.glob("chunk-*.jsonl"))
        for l in f.read_text().splitlines()
    ]
    n = len(rows)
    bad = [x for x in rows if x["verdict"] != "cert"]
    split = sum(1 for x in rows if x["splits"])
    certs = sum(x["certs"] for x in rows)
    print(
        f"done {n}/35739 reps; certificates {certs}; reps needing a split {split}; CP-SAT calls "
        f"{sum(x['cpsat'] for x in rows)}; LP fallbacks {sum(x.get('lp', 0) for x in rows)}; not excluded {len(bad)} {[(x['rep'], x['verdict']) for x in bad][:10]}"
    )
    files = sorted(PROG.glob("chunk-*.jsonl"), key=lambda f: f.stat().st_mtime)
    if len(files) >= 2 and n < 35739:
        rate = (files[-1].stat().st_mtime - files[0].stat().st_mtime) / max(
            1, n - len(files[0].read_text().splitlines())
        )
        print(f"ETA about {rate * (35739 - n) / 3600:.1f} h")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O: the checks are assertions")
    if sys.argv[1:2] == ["status"]:
        status()
    elif sys.argv[1:2] == ["check"]:
        check()
    elif sys.argv[1:2] == ["deep"]:
        deep(int(sys.argv[2]))
    else:
        ch = (
            int(sys.argv[sys.argv.index("--chunk") + 1])
            if "--chunk" in sys.argv
            else 5000
        )
        run(ch)
