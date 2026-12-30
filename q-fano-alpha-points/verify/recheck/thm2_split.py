"""Theorem 2, stage B: fixed-block split with symmetry reduction, for every case.

In a g-invariant design every fixed line l lies in one block B, and gB contains gl = l, so gB = B: fixed lines lie in
fixed blocks only. A swapped pair {T, gT} containing a fixed line would share it, and such pairs are already dropped
by build(), so in the orbit matrix the fixed rows meet fixed columns only (asserted).

Step 1: enumerate every set of pairwise line-disjoint fixed columns that exactly covers the uncovered fixed rows, with
exactly 1 - pres_inW columns inside W (Lemma 8). Step 2: reduce these choices modulo H = the elements of Stab(X)
commuting with g (from thm2.cpp, each rechecked here: it commutes with g and permutes the prescribed planes). Such a
map sends g-invariant completions of X to g-invariant completions, and it maps fixed columns to fixed columns, so a
completion with choice F exists iff one with choice h(F) does. The orbit sizes |H|/|H_F| must add up to the number
of choices. Step 3: the residual problem of each representative (swapped-pair columns only, each covering 7 line
orbits) is decided by exhaustive dancing links (dlx.cpp).

A case is closed when every representative's residual has no exact cover.

Usage:  python thm2_split.py run [first last] | status | check | crosscheck [n]
Progress: progress-split/case-NNNN.json (resumable).
"""

from __future__ import annotations

import json
import random
import sys
import time
from collections import Counter

from thm2_check import HERE, apply, build, geometry, load_cases
from thm2_dlx import dlx

OUT = HERE / "progress-split"


def load_cent() -> list[list[list[int]]]:
    out = []
    for row in (HERE / "thm2_cent.txt").read_text().splitlines():
        v = list(map(int, row.split()))
        assert len(v) % 7 == 0
        out.append([v[a : a + 7] for a in range(0, len(v), 7)])
    return out


class Case:
    def __init__(self, i: int, case: dict, cent: list[list[int]], geo) -> None:
        lines, planes, lid, pid = geo
        info: dict = {}
        self.cols, self.nrows = build(case, lines, planes, lid, pid, info)
        self.fixed, self.inW, rf = info["fixed"], info["inW"], info["row_fixed"]
        self.need = 1 - info["pres_inW"]
        self.masks = [sum(1 << r for r in c) for c in self.cols]
        self.frows = [r for r in range(self.nrows) if rf[r]]
        fm = sum(1 << r for r in self.frows)
        for j, c in enumerate(self.cols):
            if self.fixed[j]:
                assert len(c) == (7 if self.inW[j] else 5)
            else:
                assert self.masks[j] & fm == 0 and len(c) == 7
        # symmetry: each map commutes with g, permutes the prescribed planes, and maps fixed columns to fixed columns
        g = case["g"]
        pts = [frozenset().union(*(lines[l] for l in ls)) for ls in planes]
        col_of = {info["plane"][j]: j for j in range(len(self.cols)) if self.fixed[j]}
        pres = set(case["planes"])
        self.group: list[dict[int, int]] = []
        for h in cent:
            assert all(
                apply(h, apply(g, 1 << b)) == apply(g, apply(h, 1 << b))
                for b in range(7)
            )
            img = lambda t: pid[frozenset(apply(h, x) for x in pts[t])]
            assert {img(t) for t in pres} == pres
            self.group.append({j: col_of[img(t)] for t, j in col_of.items()})
        ident = {j: j for j in col_of.values()}
        # g acts trivially on fixed columns, so distinct maps can give one permutation: keep each permutation once
        self.order = len(self.group)
        uniq = {tuple(sorted(m.items())): m for m in self.group}
        self.group = list(uniq.values())
        assert ident in self.group and self.order % len(self.group) == 0
        for m in self.group:  # closed under composition: a group
            for m2 in self.group:
                assert {j: m[m2[j]] for j in ident} in self.group

    def choices(self) -> list[tuple[int, ...]]:
        F = [j for j in range(len(self.cols)) if self.fixed[j]]
        by = {r: [j for j in F if self.masks[j] >> r & 1] for r in self.frows}
        out: list[tuple[int, ...]] = []
        chosen: list[int] = []

        def rec(cov: int, w: int) -> None:
            best = None
            for r in self.frows:
                if cov >> r & 1:
                    continue
                cand = [
                    j
                    for j in by[r]
                    if self.masks[j] & cov == 0 and (w < self.need or not self.inW[j])
                ]
                if best is None or len(cand) < len(best[1]):
                    best = (r, cand)
                    if not cand:
                        return
            if best is None:
                if w == self.need:
                    out.append(tuple(sorted(chosen)))
                return
            for j in best[1]:
                chosen.append(j)
                rec(cov | self.masks[j], w + self.inW[j])
                chosen.pop()

        rec(0, 0)
        assert len(set(out)) == len(out)
        return out

    def reps(self, ch: list[tuple[int, ...]]) -> list[tuple[int, ...]]:
        allc = set(ch)
        reps, total = [], 0
        for c in ch:
            orb = {tuple(sorted(m[j] for j in c)) for m in self.group}
            assert orb <= allc  # images of choices are choices
            if c == min(orb):
                reps.append(c)
                total += len(orb)
        assert total == len(ch)  # the orbits partition the choices
        return reps

    def residual(self, c: tuple[int, ...]) -> tuple[list[list[int]], int]:
        cov = 0
        for j in c:
            assert self.masks[j] & cov == 0
            cov |= self.masks[j]
        rows = [r for r in range(self.nrows) if not cov >> r & 1]
        ix = {r: k for k, r in enumerate(rows)}
        cols = [
            [ix[r] for r in self.cols[j]]
            for j in range(len(self.cols))
            if not self.fixed[j] and self.masks[j] & cov == 0
        ]
        return cols, len(rows)


def run(first: int = 0, last: int | None = None) -> None:
    geo = geometry()
    cases, cent = load_cases(), load_cent()
    assert len(cases) == len(cent)
    OUT.mkdir(exist_ok=True)
    for i in range(first, len(cases) if last is None else last + 1):
        out = OUT / f"case-{i:04d}.json"
        if out.exists():
            continue
        t0 = time.time()
        C = Case(i, cases[i], cent[i], geo)
        ch = C.choices()
        reps = C.reps(ch) if ch else []
        nodes, bad = 0, []
        for c in reps:
            cols, n = C.residual(c)
            r = dlx(cols, n, 1)
            nodes += r["nodes"]
            if r["covers"] or not r["complete"]:
                bad.append(list(c))
        rec = {
            "case": i,
            "k": cases[i]["k"],
            "r": cases[i]["r"],
            "H": C.order, "perms": len(C.group),
            "choices": len(ch),
            "reps": len(reps),
            "nodes": nodes,
            "open": bad,
            "seconds": round(time.time() - t0, 2),
        }
        tmp = out.with_suffix(".tmp")
        tmp.write_text(json.dumps(rec))
        tmp.rename(out)
        print(json.dumps(rec), flush=True)
    left = [r["case"] for r in records() if r["open"]]
    if left:  # a recorded cover or unfinished search must not pass silently
        raise SystemExit(f"NOT CLOSED: cases {left[:20]}")


def records() -> list[dict]:
    return [json.loads(f.read_text()) for f in sorted(OUT.glob("case-*.json"))]


def status() -> None:
    n = len(load_cases())
    rs = records()
    secs = sum(r["seconds"] for r in rs)
    bad = [r["case"] for r in rs if r["open"]]
    rest = [i for i in range(n) if not (OUT / f"case-{i:04d}.json").exists()]
    hard = [r["seconds"] for r in rs if r["k"] == 3]
    print(
        f"done {len(rs)}/{n}; NOT closed {bad}; reps {sum(r['reps'] for r in rs):,} of "
        f"{sum(r['choices'] for r in rs):,} choices; {sum(r['nodes'] for r in rs):,} nodes; {secs / 60:.0f} min; "
        f"k=3 done {len(hard)}/59; next {rest[:1]}"
    )


def check() -> None:
    n = len(load_cases())
    rs = records()
    assert sorted(r["case"] for r in rs) == list(range(n))
    assert all(not r["open"] for r in rs)
    print(
        f"PASS: {n}/{n} (set, involution) cases closed; {sum(r['reps'] for r in rs):,} residual problems, "
        f"{sum(r['nodes'] for r in rs):,} search nodes",
        flush=True,
    )


def crosscheck(n: int = 40, seed: int = 1) -> None:
    """Re-decide random representatives' residuals with CP-SAT (a different solver)."""
    from ortools.sat.python import cp_model

    geo = geometry()
    cases, cent = load_cases(), load_cent()
    rnd = random.Random(seed)
    done = [r["case"] for r in records()]
    tally: Counter = Counter()
    for _ in range(n):
        i = rnd.choice(done)
        C = Case(i, cases[i], cent[i], geo)
        reps = C.reps(C.choices())
        if not reps:
            tally["no choices"] += 1
            continue
        cols, nr = C.residual(rnd.choice(reps))
        m = cp_model.CpModel()
        x = [m.NewBoolVar("") for _ in cols]
        by: list[list] = [[] for _ in range(nr)]
        for j, c in enumerate(cols):
            for r in c:
                by[r].append(x[j])
        for r in range(nr):
            m.AddExactlyOne(by[r])
        sv = cp_model.CpSolver()
        sv.parameters.num_workers = 1
        sv.parameters.max_time_in_seconds = 120
        st = sv.Solve(m)
        assert st != cp_model.FEASIBLE and st != cp_model.OPTIMAL, (
            f"case {i}: CP-SAT found a cover"
        )
        tally["infeasible" if st == cp_model.INFEASIBLE else "unknown"] += 1
    print(f"crosscheck: {dict(tally)}", flush=True)
    assert tally["unknown"] == 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O: the checks are assertions")
    a = sys.argv[1:] or ["status"]
    if a[0] == "run":
        run(*map(int, a[1:]))
    elif a[0] == "crosscheck":
        crosscheck(*map(int, a[1:]))
    else:
        {"status": status, "check": check}[a[0]]()
