"""Targeted check of Codex round-2 Section 2 (T2), aimed at the branch local4.py never reached: edges of B,
B-degree-2 vertices, the key exchange, and odd cycles of B paid for by heavy vertices.

Differences from local4.py:
- structured dense triangle-free bases (C5/C7 blow-ups, Petersen, Clebsch, Mycielski, random dense), lists of size
  2-4 drawn from 3-5 colours, plus some vertices with |L| in 5..6 kept only when d_{H2}(x) <= 3 (second branch of T2);
- EVERY maximum packing with maximum |D| is checked (enumerated up to a cap), not one solver answer;
- extra assertions: |A_x| + d_B(x) <= d_{H2}(x); #odd B-cycles <= #heavy vertices; each B edge between two
  B-degree-2 vertices has a heavy partner; final cover cost <= 2 nu.
Units: one seed = one unit; results appended to progress file; resumable.
  run:    python -I local4b.py run <progress.jsonl> <seed_from> <seed_to> [--mutate]
  status: python -I local4b.py status <progress.jsonl>
--mutate drops the |D| tie-break (any maximum packing): the key-exchange assertion is expected to fail sometimes.
"""

from __future__ import annotations

import itertools
import json
import os
import random
import sys
import time

from ortools.sat.python import cp_model

Edge = tuple[int, int]
CAP = 40  # max tie-broken packings checked per instance
T_LIMIT = 18  # exhaustive choice of T only when |V_B| <= T_LIMIT


def blowup(
    base: list[Edge], nb: int, sizes: list[int], rng: random.Random, p: float
) -> list[Edge]:
    parts, c = [], 0
    for s in sizes:
        parts.append(list(range(c, c + s)))
        c += s
    E = [
        (min(u, w), max(u, w))
        for a, b in base
        for u in parts[a]
        for w in parts[b]
        if rng.random() < p
    ]
    return sorted(set(E))


def mycielski(E: list[Edge], n: int) -> tuple[list[Edge], int]:
    F = (
        list(E)
        + [(u, w + n) for u, w in E]
        + [(w, u + n) for u, w in E]
        + [(v + n, 2 * n) for v in range(n)]
    )
    return sorted((min(a, b), max(a, b)) for a, b in F), 2 * n + 1


def petersen() -> list[Edge]:
    out = (
        [(i, (i + 1) % 5) for i in range(5)]
        + [(i, i + 5) for i in range(5)]
        + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    )
    return sorted((min(a, b), max(a, b)) for a, b in out)


def clebsch() -> list[Edge]:
    V = list(range(16))
    E = []
    for a, b in itertools.combinations(V, 2):
        x = a ^ b
        if bin(x).count("1") == 1 or x == 15:
            E.append((a, b))
    return E


def rand_tf(n: int, p: float, rng: random.Random) -> list[Edge]:
    adj = [set() for _ in range(n)]
    E = []
    pairs = list(itertools.combinations(range(n), 2))
    rng.shuffle(pairs)
    for u, w in pairs:
        if rng.random() < p and not (adj[u] & adj[w]):
            E.append((u, w))
            adj[u].add(w)
            adj[w].add(u)
    return sorted(E)


def gen(rng: random.Random) -> tuple[int, list[Edge]]:
    kind = rng.choice(["c5", "c7", "pet", "cle", "myc", "rand"])
    if kind == "c5":
        sz = [rng.randint(1, 3) for _ in range(5)]
        return sum(sz), blowup(
            [(i, (i + 1) % 5) for i in range(5)], 5, sz, rng, rng.uniform(0.6, 1)
        )
    if kind == "c7":
        sz = [rng.randint(1, 2) for _ in range(7)]
        return sum(sz), blowup(
            [(i, (i + 1) % 7) for i in range(7)], 7, sz, rng, rng.uniform(0.7, 1)
        )
    if kind == "pet":
        return 10, petersen()
    if kind == "cle":
        return 16, clebsch()
    if kind == "myc":
        E, n = mycielski([(i, (i + 1) % 5) for i in range(5)], 5)
        return n, E
    n = rng.randint(8, 14)
    return n, rand_tf(n, rng.uniform(0.5, 0.95), rng)


def lists(n: int, E: list[Edge], rng: random.Random) -> list[set[int]] | None:
    k = rng.randint(4, 6)
    L = [set(rng.sample(range(k), rng.choice([3, 4, 4, 4]))) for _ in range(n)]
    if (
        k == 5
    ):  # a few vertices with |L| = 5; kept only if hypothesis holds via d_H2 <= 3
        for v in rng.sample(range(n), min(n, rng.randint(0, 2))):
            L[v] = set(range(rng.randint(5, k)))
    dH2 = [0] * n
    for u, w in E:
        if len(L[u] & L[w]) >= 2:
            dH2[u] += 1
            dH2[w] += 1
    if any(len(L[v]) > 4 and dH2[v] > 3 for v in range(n)):
        return None
    return L


class Model:
    def __init__(self, n: int, E: list[Edge], L: list[set[int]]):
        self.m = m = cp_model.CpModel()
        self.E = E
        self.x = {
            (e, s): m.NewBoolVar("") for e in E for s in sorted(L[e[0]] & L[e[1]])
        }
        for e in E:
            m.Add(sum(v for (f, s), v in self.x.items() if f == e) <= 1)
        pres = {}
        for v in range(n):
            for s in L[v]:
                t = [self.x[e, s] for e in E if v in e and (e, s) in self.x]
                pres[v, s] = b = m.NewBoolVar("")
                m.Add(sum(t) == b) if t else m.Add(b == 0)
        self.dz = []
        for u, w in E:
            ors = []
            for s in sorted(L[u] & L[w]):
                b = m.NewBoolVar("")
                m.AddBoolAnd([pres[u, s].Not(), pres[w, s].Not()]).OnlyEnforceIf(b)
                m.AddBoolOr([pres[u, s], pres[w, s]]).OnlyEnforceIf(b.Not())
                ors.append(b)
            if not ors:
                continue
            z = m.NewBoolVar("")
            m.AddBoolOr(ors).OnlyEnforceIf(z)
            m.AddBoolAnd([o.Not() for o in ors]).OnlyEnforceIf(z.Not())
            self.dz.append(z)


def optimum(n, E, L, expr_of) -> int:
    M = Model(n, E, L)
    M.m.Maximize(expr_of(M))
    sv = cp_model.CpSolver()
    sv.parameters.max_time_in_seconds = 60
    sv.parameters.num_workers = 4
    assert sv.Solve(M.m) == cp_model.OPTIMAL
    return int(round(sv.ObjectiveValue()))


class Col(cp_model.CpSolverSolutionCallback):
    def __init__(self, M: Model):
        super().__init__()
        self.M = M
        self.sols: list[dict[Edge, int]] = []

    def on_solution_callback(self):
        self.sols.append({e: s for (e, s), v in self.M.x.items() if self.Value(v)})
        if len(self.sols) >= CAP:
            self.StopSearch()


def packings(n, E, L, mutate: bool) -> tuple[int, list[dict[Edge, int]]]:
    nu = optimum(n, E, L, lambda M: sum(M.x.values()))
    M = Model(n, E, L)
    M.m.Add(sum(M.x.values()) == nu)
    if not mutate:
        dmax = optimum(
            n, E, L, lambda M2: sum(M2.dz) if M2.m.Add(sum(M2.x.values()) == nu) else 0
        )
        M.m.Add(sum(M.dz) == dmax)
    sv = cp_model.CpSolver()
    sv.parameters.enumerate_all_solutions = True
    sv.parameters.num_workers = 1
    sv.parameters.max_time_in_seconds = 60
    cb = Col(M)
    stt = sv.Solve(M.m, cb)
    assert stt in (cp_model.OPTIMAL, cp_model.FEASIBLE) and cb.sols, ("enumeration failed", sv.StatusName(stt))
    # dedupe (aux vars can repeat a colouring)
    seen, out = set(), []
    for c in cb.sols:
        k = tuple(sorted(c.items()))
        if k not in seen:
            seen.add(k)
            out.append(c)
    return nu, out


def check_one(n, E, L, col, nu, st: dict) -> str | None:
    """Returns None if all assertions hold, else a failure label."""
    adj = [set() for _ in range(n)]
    for u, w in E:
        adj[u].add(w)
        adj[w].add(u)
    cl = lambda u, w: col.get((min(u, w), max(u, w)))
    present = [set() for _ in range(n)]
    for (u, w), s in col.items():
        present[u].add(s)
        present[w].add(s)
    U = [L[v] - present[v] for v in range(n)]
    D = [(u, w) for u, w in E if U[u] & U[w]]
    Dset = set(D)
    if any(e not in col for e in D):
        return "D uncoloured"
    R = [set(U[v]) for v in range(n)]
    for v in range(n):
        ch = True
        while ch:
            ch = False
            for y in adj[v]:
                j = cl(v, y)
                if j is not None and j not in R[v] and R[v] & U[y]:
                    R[v].add(j)
                    ch = True
    for u, w in E:
        if (u, w) not in col and R[u] & R[w]:
            return "uncoloured edge, common closure colour"
    d = [sum(1 for e in D if v in e) for v in range(n)]
    A = [R[v] - U[v] for v in range(n)]
    dH2 = [sum(1 for y in adj[v] if len(L[v] & L[y]) >= 2) for v in range(n)]
    VB = [v for v in range(n) if d[v] > 0]
    B = [
        (u, w)
        for u, w in E
        if d[u] > 0 and d[w] > 0 and R[u] & R[w] and cl(u, w) not in R[u] | R[w]
    ]
    dB = {v: sum(1 for e in B if v in e) for v in VB}
    for v in range(n):
        if d[v] > len(A[v]):
            return "d_x > |A_x|"
        if d[v] == 0 and A[v]:
            return "A_x nonempty with d_x = 0"
    for v in VB:
        if len(A[v]) + dB[v] > min(len(L[v]) - 1, dH2[v]):
            return "|A|+d_B bound"
        if dB[v] > 2:
            return "B degree > 2"
    heavy = {v for v in VB if d[v] >= 2}
    part = {
        v: next(y for y in adj[v] if (min(v, y), max(v, y)) in Dset)
        for v in VB
        if d[v] == 1
    }
    for u, w in B:
        if dB[u] == 2 and dB[w] == 2:
            st["key_exchange_edges"] += 1
            if part[u] not in heavy and part[w] not in heavy:
                return "key exchange"
    # B components, odd cycles
    badj = {v: set() for v in VB}
    for u, w in B:
        badj[u].add(w)
        badj[w].add(u)
    seenv, odd = set(), 0
    for v in VB:
        if v in seenv:
            continue
        comp, stack = [], [v]
        seenv.add(v)
        while stack:
            a = stack.pop()
            comp.append(a)
            for b in badj[a]:
                if b not in seenv:
                    seenv.add(b)
                    stack.append(b)
        ne = sum(len(badj[a]) for a in comp) // 2
        st["bcomp"] = max(st.get("bcomp", 0), len(comp))
        if len(comp) > 1 and ne == len(comp):
            st["cycles"] += 1
            if len(comp) % 2:
                odd += 1
                st["odd_cycles"] += 1
    if odd > len(heavy):
        return "odd cycles > heavy"
    if B:
        st["with_B_edges"] += 1
    if any(x == 2 for x in dB.values()):
        st["with_Bdeg2"] += 1
    if heavy:
        st["with_heavy"] += 1
    # best T (brute force if small, else the proof's component rule is not reimplemented: skip)
    if len(VB) > T_LIMIT:
        st["T_skipped"] += 1
        return None
    best = max(
        (sum(d[v] for v in T) - sum(1 for u, w in B if u in T and w in T), T)
        for r in range(len(VB) + 1)
        for T in map(set, itertools.combinations(VB, r))
    )
    if best[0] < len(D):
        return "gain < |D|"
    W = [R[v] if v in best[1] else U[v] for v in range(n)]
    cost = sum(len(L[v]) - len(W[v]) for v in range(n)) + sum(
        1 for u, w in E if W[u] & W[w]
    )
    if cost > 2 * nu:
        return "cover > 2nu"
    return None


def run(path: str, a: int, b: int, mutate: bool) -> None:
    done = set()
    if os.path.exists(path):
        for line in open(path):
            done.add(json.loads(line)["seed"])
    for seed in range(a, b):
        if seed in done:
            continue
        rng = random.Random(seed)
        t0 = time.time()
        st = dict(
            instances=0,
            packings=0,
            with_B_edges=0,
            with_Bdeg2=0,
            with_heavy=0,
            cycles=0,
            odd_cycles=0,
            key_exchange_edges=0,
            T_skipped=0,
        )
        fails = []
        for _ in range(10):
            n, E = gen(rng)
            L = lists(n, E, rng)
            if L is None or not E:
                continue
            nu, cols = packings(n, E, L, mutate)
            st["instances"] += 1
            for col in cols:
                st["packings"] += 1
                f = check_one(n, E, L, col, nu, st)
                if f:
                    fails.append(
                        dict(
                            fail=f,
                            n=n,
                            E=E,
                            L=[sorted(x) for x in L],
                            col=[[list(e), s] for e, s in col.items()],
                        )
                    )
        with open(path, "a") as fh:
            fh.write(
                json.dumps(
                    dict(
                        seed=seed,
                        secs=round(time.time() - t0, 1),
                        stats=st,
                        fails=fails[:3],
                        nfail=len(fails),
                    )
                )
                + "\n"
            )


def status(path: str) -> None:
    tot, nf, seeds, secs, labels = {}, 0, 0, 0.0, {}
    for line in open(path):
        r = json.loads(line)
        seeds += 1
        secs += r["secs"]
        nf += r["nfail"]
        for k, v in r["stats"].items():
            tot[k] = tot.get(k, 0) + v
        for f in r["fails"]:
            labels[f["fail"]] = labels.get(f["fail"], 0) + 1
    print(f"seeds={seeds} secs={secs:.0f} failures={nf} {labels}")
    print(tot)
    if nf:
        sys.exit(1)


if __name__ == "__main__":
    if sys.argv[1] == "run":
        run(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), "--mutate" in sys.argv)
    else:
        status(sys.argv[2])
