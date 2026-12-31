"""Claude's independent check: Conjecture 4.6 for every connected graph on 2..7 vertices.

For each connected graph G in the NetworkX atlas (2 to 7 vertices) with maximum degree D:
  * decide whether G is Class 1 (proper edge colouring with D colours), by CP-SAT;
  * if G is Class 2, show that its symmetric digraph has no type-(2,3) arc colouring with D colours
    (no two arcs leaving a vertex alike, no monochromatic 2-path u->v->w with u != w), by CP-SAT.
A type-(2,3) colouring with D colours on a Class 2 graph would be a counterexample. Shares no code with the
search in the Codex round-1 files (small.py there). Usage: python3 -I claude_small_graphs.py
"""

from __future__ import annotations

import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from ortools.sat.python import cp_model

# Table stated in the README: vertices -> (Class 1, Class 2) among connected graphs.
EXPECTED: dict[int, tuple[int, int]] = {
    2: (1, 0),
    3: (1, 1),
    4: (6, 0),
    5: (17, 4),
    6: (109, 3),
    7: (821, 32),
}


def solve(model: cp_model.CpModel) -> bool:
    s = cp_model.CpSolver()
    s.parameters.num_workers = 1
    s.parameters.max_time_in_seconds = 60.0
    st = s.Solve(model)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE, cp_model.INFEASIBLE):
        raise RuntimeError("solver gave no verdict: inconclusive, not a rejection")
    return st != cp_model.INFEASIBLE


def class1(G: nx.Graph, k: int) -> bool:
    m = cp_model.CpModel()
    x = {(e, c): m.NewBoolVar("") for e in G.edges for c in range(k)}
    for e in G.edges:
        m.AddExactlyOne(x[e, c] for c in range(k))
    for v in G:
        inc = [e for e in G.edges if v in e]
        for c in range(k):
            m.AddAtMostOne(x[e, c] for e in inc)
    return solve(m)


def arc23(G: nx.Graph, k: int) -> bool:
    m = cp_model.CpModel()
    arcs = [(u, v) for u, v in G.edges] + [(v, u) for u, v in G.edges]
    y = {(a, c): m.NewBoolVar("") for a in arcs for c in range(k)}
    for a in arcs:
        m.AddExactlyOne(y[a, c] for c in range(k))
    for u in G:
        for c in range(k):  # no monochromatic source
            m.AddAtMostOne(y[(u, v), c] for v in G[u])
    for u, v in arcs:  # no monochromatic 2-path u->v->w, w != u
        for w in G[v]:
            if w != u:
                for c in range(k):
                    m.AddBoolOr([y[(u, v), c].Not(), y[(v, w), c].Not()])
    return solve(m)


def main() -> None:
    table: dict[int, list[int]] = {n: [0, 0] for n in EXPECTED}
    counterexamples = 0
    for G in graph_atlas_g():
        n = G.number_of_nodes()
        if n < 2 or n > 7 or not nx.is_connected(G):
            continue
        k = max(d for _, d in G.degree)
        if class1(G, k):
            table[n][0] += 1
        else:
            table[n][1] += 1
            if arc23(G, k):
                counterexamples += 1
                print("COUNTEREXAMPLE", sorted(G.edges))
    for n in sorted(table):
        print(f"n={n}: Class 1 {table[n][0]}, Class 2 {table[n][1]}")
    total = sum(sum(t) for t in table.values())
    print(
        f"connected graphs {total}, Class 2 {sum(t[1] for t in table.values())}, counterexamples {counterexamples}"
    )
    if total != 995:
        raise SystemExit(f"FAIL: {total} connected graphs, expected 995")
    if {n: tuple(t) for n, t in table.items()} != EXPECTED:
        raise SystemExit("FAIL: graph counts differ from the expected table")
    if counterexamples != 0:
        raise SystemExit(f"FAIL: {counterexamples} counterexamples")
    print(
        "OK: no connected Class 2 graph on 2 to 7 vertices has a type-(2,3) colouring with Delta colours"
    )


if __name__ == "__main__":
    main()
