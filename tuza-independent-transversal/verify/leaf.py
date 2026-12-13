"""Independent check of Codex round-2 §4 (leaf rule) by running the proof's lifting construction.
Instance: triangle-free base H on n vertices, layers N(s) (subsets of V(H)); triangles (s,u,w) with uw in E(H), u,w in N(s).
Mode 'leaf': pick a layer i overlapping at most one other layer; random maximum matching M of H_i; remainder = delete
  layer i and base edges M; exact optimal cover (X, C_s) of remainder by CP-SAT; lift as in the proof
  (pay D, cover layer i by V(M) minus one omitted endpoint per D edge with no unmatched neighbour); assert the lift is a
  valid cover of the original and costs <= tau(remainder) + 2|M|.
Mode 'equal': layers = one arbitrary layer i + k >= 2 layers with identical edge sets; peel i first, make the remainder
  cover symmetric (smallest C on all equal layers), lift; same assertions.
Also asserts tau <= 2 nu on the original directly.
  python -I leaf.py <mode> <seed> <count>
"""

from __future__ import annotations

import itertools
import random
import sys

import networkx as nx
from ortools.sat.python import cp_model

Edge = tuple[int, int]


def tri_free(n: int, p: float, rng: random.Random) -> set[Edge]:
    adj = [set() for _ in range(n)]
    E = set()
    pairs = list(itertools.combinations(range(n), 2))
    rng.shuffle(pairs)
    for u, w in pairs:
        if rng.random() < p and not (adj[u] & adj[w]):
            E.add((u, w))
            adj[u].add(w)
            adj[w].add(u)
    return E


def layer_edges(E: set[Edge], N: set[int]) -> set[Edge]:
    return {e for e in E if e[0] in N and e[1] in N}


def triangles(E, layers):  # (s, edge)
    return [(s, e) for s, N in layers.items() for e in layer_edges(E, N)]


def opt_cover(E, layers):
    T = triangles(E, layers)
    m = cp_model.CpModel()
    x = {e: m.NewBoolVar("") for e in {e for _, e in T}}
    y = {(s, v): m.NewBoolVar("") for s, N in layers.items() for v in N}
    for s, (u, w) in T:
        m.AddBoolOr([x[(u, w)], y[s, u], y[s, w]])
    m.Minimize(sum(x.values()) + sum(y.values()))
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = 4
    sv.parameters.max_time_in_seconds = 60
    assert sv.Solve(m) == cp_model.OPTIMAL
    X = {e for e, v in x.items() if sv.Value(v)}
    C = {s: {v for v in N if sv.Value(y[s, v])} for s, N in layers.items()}
    return int(sv.ObjectiveValue()), X, C


def opt_pack(E, layers):
    T = triangles(E, layers)
    if not T:
        return 0
    m = cp_model.CpModel()
    z = {t: m.NewBoolVar("") for t in T}
    for e in {e for _, e in T}:
        m.Add(sum(z[t] for t in T if t[1] == e) <= 1)
    for s, N in layers.items():
        for v in N:
            m.Add(sum(z[t] for t in T if t[0] == s and v in t[1]) <= 1)
    m.Maximize(sum(z.values()))
    sv = cp_model.CpSolver()
    sv.parameters.num_workers = 4
    sv.parameters.max_time_in_seconds = 60
    assert sv.Solve(m) == cp_model.OPTIMAL
    return int(sv.ObjectiveValue())


def valid(E, layers, X, C) -> bool:
    return all(e in X or e[0] in C[s] or e[1] in C[s] for s, e in triangles(E, layers))


def overlap(E, layers, i):
    Ei = layer_edges(E, layers[i])
    return [j for j in layers if j != i and Ei & layer_edges(E, layers[j])]


def lift(E, layers, i, rng, symmetric_group=None):
    A = layer_edges(E, layers[i])
    g = nx.Graph()
    g.add_nodes_from(layers[i])
    g.add_edges_from(A)
    # random maximum matching: shuffle edge order via random weights then max-cardinality
    for u, w in g.edges:
        g[u][w]["w"] = rng.random()
    M = {
        tuple(sorted(e))
        for e in nx.max_weight_matching(g, maxcardinality=True, weight="w")
    }
    assert (
        len(M) == len(nx.max_weight_matching(nx.Graph(list(A)), maxcardinality=True))
        if A
        else True
    )
    E2 = E - M
    lay2 = {s: N for s, N in layers.items() if s != i}
    t2, X, C = opt_cover(E2, lay2)
    if symmetric_group:
        best = min((C[s] for s in symmetric_group), key=len)
        for s in symmetric_group:
            C[s] = set(best) & layers[s]
        assert valid(E2, lay2, X, C)
    VM = {v for e in M for v in e}
    unm = set(layers[i]) - VM
    D = {
        e
        for e in M
        if any(
            e in layer_edges(E, N) and e[0] not in C[s] and e[1] not in C[s]
            for s, N in lay2.items()
        )
    }
    nbr = {v: {w for e in A for w in e if v in e and w != v} for v in layers[i]}
    O = set()
    for u, w in D:
        cand = [v for v in (u, w) if not (nbr[v] & unm)]
        assert cand, "no omittable endpoint"
        O.add(cand[0])
    Ci = VM - O
    C_full = dict(C)
    C_full[i] = Ci
    X_full = X | D
    assert valid(E, layers, X_full, C_full), "lifted cover invalid"
    cost = len(X_full) + sum(len(c) for c in C_full.values())
    assert cost <= t2 + 2 * len(M), f"lift cost {cost} > {t2} + 2*{len(M)}"
    return len(D)


def main(mode: str, seed: int, count: int) -> None:
    rng = random.Random(seed)
    done = withD = 0
    while done < count:
        n = rng.randint(5, 10)
        E = tri_free(n, rng.uniform(0.4, 0.9), rng)
        if mode == "leaf":
            k = rng.randint(2, 5)
            layers = {s: set(rng.sample(range(n), rng.randint(2, n))) for s in range(k)}
            leaves = [
                i
                for i in layers
                if len(overlap(E, layers, i)) <= 1 and layer_edges(E, layers[i])
            ]
            if not leaves:
                continue
            i = rng.choice(leaves)
            grp = None
        else:
            base = set(rng.sample(range(n), rng.randint(3, n)))
            Eb = layer_edges(E, base)
            if not Eb:
                continue
            k = rng.randint(2, 4)
            # identical edge sets, different isolated vertices
            core = {v for e in Eb for v in e}
            layers = {
                s: core
                | set(
                    rng.sample(
                        sorted(set(range(n)) - core), rng.randint(0, n - len(core))
                    )
                )
                for s in range(k)
            }
            layers = {s: N for s, N in layers.items() if layer_edges(E, N) == Eb}
            if len(layers) < 2:
                continue
            i = 99
            layers[i] = set(rng.sample(range(n), rng.randint(2, n)))
            if not layer_edges(E, layers[i]):
                continue
            grp = [s for s in layers if s != i]
        withD += lift(E, layers, i, rng, grp) > 0
        nu = opt_pack(E, layers)
        tau, _, _ = opt_cover(E, layers)
        assert tau <= 2 * nu, f"Tuza fails?! tau {tau} nu {nu}"
        done += 1
    print(
        f"mode={mode} seed={seed} instances={done} with D nonempty={withD}: all assertions passed"
    )


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
