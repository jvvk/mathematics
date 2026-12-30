"""Theorem 2: audit of the fixed-block split (thm2_split.py) and dancing links (dlx.cpp), for mutation testing.

Every real residual is infeasible, so a bug that hides completions cannot show up in the run's outcome. This audit
recomputes each step of the split by a different route, on a few cases, and plants faults where the run must react:

1. dlx selftest: Steiner triple system counts 30 (7 points), 840 (9), 0 with a finished search (8), decoy 1.
2. Choices: the number of fixed-row exact covers with 1 - pres_inW columns inside W, counted by CP-SAT solution
   enumeration on the orbit matrix (not by Case.choices), equals len(Case.choices()) and the stored record.
3. Representatives: their number equals the Burnside orbit count (1/|G|) sum_m #{choices fixed by m}, computed from
   the permutation group alone, and the stored record.
4. Residuals: for several representatives, the residual equals the swapped-pair columns disjoint from the chosen
   ones, recomputed with sets, and dlx on it repeats the stored verdict.
5. run(): rerun one case into a scratch folder; the record must match the stored one (choices, reps, nodes, open).
   Then with dlx replaced by a fake that reports a cover, and then an unfinished search, the record must list the
   case as open and run() must exit with an error.

Usage:  python thm2_audit.py        (prints AUDIT PASS; any failure raises)
"""

from __future__ import annotations

import contextlib
import io
import json
import tempfile
from pathlib import Path

import thm2_split as S
from thm2_check import apply, geometry
from thm2_dlx import dlx, selftest

CHOICE_CASES = [
    648,
    722,
    460,
    14,
]  # pres_inW 0 (H 32), 1 (H 48), 1 (H 8), the hard type r = 3 with C prescribed
RUN_CASE = 722


def stored(i: int) -> dict:
    return json.loads((S.OUT / f"case-{i:04d}.json").read_text())


def cpsat_choices(C: S.Case, case: dict, geo) -> int:
    from ortools.sat.python import cp_model

    F = [j for j in range(len(C.cols)) if C.fixed[j]]
    m = cp_model.CpModel()
    x = {j: m.NewBoolVar(f"x{j}") for j in F}
    on: dict[int, list] = {}
    for j in F:
        for r in C.cols[j]:
            on.setdefault(r, []).append(x[j])
    frows = {
        r
        for r in range(C.nrows)
        if all(C.fixed[j] for j in range(len(C.cols)) if r in C.cols[j])
        and any(C.fixed[j] for j in range(len(C.cols)) if r in C.cols[j])
    }
    assert frows == set(C.frows), (
        "fixed rows differ from the rows met by fixed columns only"
    )
    for r in range(C.nrows):
        if r in frows:
            m.AddExactlyOne(on[r])
        elif r in on:
            m.AddAtMostOne(on[r])
    # Lemma 3 from the case data: exactly one block inside W = Fix(g), so 1 - (prescribed planes inside W) more
    lines, planes, _, _ = geo
    g = case["g"]
    pres_in = sum(
        all(apply(g, x) == x for l in planes[t] for x in lines[l]) for t in case["planes"]
    )
    assert pres_in in (0, 1)
    m.Add(sum(x[j] for j in F if C.inW[j]) == 1 - pres_in)

    class Count(cp_model.CpSolverSolutionCallback):
        def __init__(self) -> None:
            super().__init__()
            self.n = 0

        def on_solution_callback(self) -> None:
            self.n += 1

    sv = cp_model.CpSolver()
    sv.parameters.enumerate_all_solutions = True
    sv.parameters.num_workers = 1
    cb = Count()
    st = sv.Solve(m, cb)
    assert st in (cp_model.OPTIMAL, cp_model.INFEASIBLE), "enumeration did not finish"
    return cb.n


def burnside(C: S.Case, ch: list[tuple[int, ...]]) -> int:
    fix = sum(sum(tuple(sorted(m[j] for j in c)) == c for c in ch) for m in C.group)
    assert fix % len(C.group) == 0
    return fix // len(C.group)


def residual_by_sets(C: S.Case, c: tuple[int, ...]) -> tuple[set[frozenset[int]], int]:
    used = set().union(*(set(C.cols[j]) for j in c))
    rows = sorted(set(range(C.nrows)) - used)
    ix = {r: k for k, r in enumerate(rows)}
    cols = {
        frozenset(ix[r] for r in C.cols[j])
        for j in range(len(C.cols))
        if not C.fixed[j] and not used & set(C.cols[j])
    }
    return cols, len(rows)


def main() -> None:
    selftest()
    geo = geometry()
    cases, cent = S.load_cases(), S.load_cent()
    for i in CHOICE_CASES:
        C = S.Case(i, cases[i], cent[i], geo)
        ch = C.choices()
        rec = stored(i)
        n = cpsat_choices(C, cases[i], geo)
        assert len(ch) == n == rec["choices"], (i, len(ch), n, rec["choices"])
        reps = C.reps(ch)
        b = burnside(C, ch)
        assert len(reps) == b == rec["reps"], (i, len(reps), b, rec["reps"])
        for c in reps[:: max(1, len(reps) // 6)][:6]:
            cols, nr = C.residual(c)
            want, wn = residual_by_sets(C, c)
            assert (
                nr == wn
                and {frozenset(x) for x in cols} == want
                and len(cols) == len(want)
            ), i
            if rec["k"] == 4:
                r = dlx(cols, nr, 1)
                assert r["covers"] == 0 and r["complete"], i
        print(
            f"case {i}: choices {n}, reps {b} (|G| {len(C.group)}), residuals agree",
            flush=True,
        )

    with tempfile.TemporaryDirectory() as d:
        S.OUT = Path(d)
        S.run(RUN_CASE, RUN_CASE)
        got = json.loads((S.OUT / f"case-{RUN_CASE:04d}.json").read_text())
        want = json.loads(
            (
                Path(__file__).resolve().parent
                / "progress-split"
                / f"case-{RUN_CASE:04d}.json"
            ).read_text()
        )
        for k in ("choices", "reps", "nodes", "open", "H", "perms"):
            assert got[k] == want[k], (k, got[k], want[k])
        for fake in (
            {"covers": 1, "nodes": 0, "complete": True},
            {"covers": 0, "nodes": 0, "complete": False},
        ):
            S.OUT = Path(d) / json.dumps(fake["covers"])
            S.OUT.mkdir()
            S.dlx = lambda cols, n, limit=1, timeout=None, f=fake: dict(f)
            with contextlib.redirect_stdout(io.StringIO()):
                try:
                    S.run(RUN_CASE, RUN_CASE)
                    raise AssertionError(("run() exited normally with a planted fault", fake))
                except SystemExit as e:  # run() must stop with an error naming the case
                    assert "NOT CLOSED" in str(e) and str(RUN_CASE) in str(e), e
            bad = json.loads((S.OUT / f"case-{RUN_CASE:04d}.json").read_text())
            assert bad["open"] and len(bad["open"]) == bad["reps"], (
                "planted fault not reported",
                fake,
            )
        S.dlx = dlx
    print("AUDIT PASS", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O: the checks are assertions")
    main()
