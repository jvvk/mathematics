"""Hill-climb toward instances that exercise T2's B branch (B edges, B-degree-2 vertices, key-exchange edges,
B cycles, odd B cycles), checking every visited instance with local4b.check_one over all tie-broken packings.
One unit = one climb (seed). Progress appended to a jsonl file; resumable.
  run:    python -I climb.py run <progress.jsonl> <seed_from> <seed_to> [--mutate]
  status: python -I climb.py status <progress.jsonl>
"""

from __future__ import annotations

import json
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import local4b as L4

STEPS = 500
KEYS = ["with_B_edges", "with_Bdeg2", "cycles", "odd_cycles", "key_exchange_edges", "bcomp"]
WT = dict(with_B_edges=1, with_Bdeg2=4, cycles=8, odd_cycles=30, key_exchange_edges=15, bcomp=3)


def triangle_free_ok(E: set, n: int) -> bool:
    adj = [set() for _ in range(n)]
    for u, w in E:
        adj[u].add(w)
        adj[w].add(u)
    return all(not (adj[u] & adj[w]) for u, w in E)


def hyp_ok(n, E, L) -> bool:
    dH2 = [0] * n
    for u, w in E:
        if len(L[u] & L[w]) >= 2:
            dH2[u] += 1
            dH2[w] += 1
    return all(len(L[v]) <= 4 or dH2[v] <= 3 for v in range(n))


def evaluate(n, E, L, mutate, tot, fails) -> float:
    E = sorted(E)
    nu, cols = L4.packings(n, E, L, mutate)
    best = 0.0
    for col in cols:
        st = {
            k: 0
            for k in [
                "with_B_edges",
                "with_Bdeg2",
                "with_heavy",
                "cycles",
                "odd_cycles",
                "key_exchange_edges",
                "T_skipped",
                "bcomp",
            ]
        }
        f = L4.check_one(n, E, L, col, nu, st)
        tot["packings"] += 1
        for k in KEYS:
            tot[k] += st[k] > (2 if k == "bcomp" else 0)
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
        best = max(best, sum(WT[k] * st[k] for k in KEYS))
    return best


def climb(seed: int, mutate: bool) -> dict:
    rng = random.Random(seed)
    while True:
        n, E = L4.gen(rng)
        Ls = L4.lists(n, E, rng)
        if Ls and E:
            break
    E = set(E)
    k = max(max(x) for x in Ls) + 1
    tot = dict(packings=0, **{k2: 0 for k2 in KEYS})
    fails: list = []
    cur = evaluate(n, E, Ls, mutate, tot, fails)
    best = cur
    for _ in range(STEPS):
        E2, L2 = set(E), [set(x) for x in Ls]
        r = rng.random()
        if r < 0.4:
            u, w = sorted(rng.sample(range(n), 2))
            if (u, w) in E2:
                E2.discard((u, w))
            else:
                E2.add((u, w))
        else:
            v = rng.randrange(n)
            c = rng.randrange(k)
            if c in L2[v] and len(L2[v]) > 2:
                L2[v].discard(c)
            elif c not in L2[v] and len(L2[v]) < 6:
                L2[v].add(c)
        if not E2 or not triangle_free_ok(E2, n) or not hyp_ok(n, E2, L2):
            continue
        sc = evaluate(n, E2, L2, mutate, tot, fails)
        if sc >= cur or rng.random() < 0.05:
            E, Ls, cur = E2, L2, sc
        best = max(best, sc)
        if fails and len(fails) >= 3:
            break
    return dict(stats=tot, best=best, fails=fails[:3], nfail=len(fails))


def run(path, a, b, mutate):
    done = (
        {json.loads(l)["seed"] for l in open(path)} if os.path.exists(path) else set()
    )
    for seed in range(a, b):
        if seed in done:
            continue
        t0 = time.time()
        r = climb(seed, mutate)
        r.update(seed=seed, secs=round(time.time() - t0, 1))
        with open(path, "a") as fh:
            fh.write(json.dumps(r) + "\n")


def status(path):
    tot, nf, seeds, secs, labels, best = {}, 0, 0, 0.0, {}, 0
    for l in open(path):
        r = json.loads(l)
        seeds += 1
        secs += r["secs"]
        nf += r["nfail"]
        best = max(best, r["best"])
        for k, v in r["stats"].items():
            tot[k] = tot.get(k, 0) + v
        for f in r["fails"]:
            labels[f["fail"]] = labels.get(f["fail"], 0) + 1
    print(f"climbs={seeds} secs={secs:.0f} failures={nf} {labels} best_score={best}")
    print("packings hitting each branch:", tot)
    if nf:
        sys.exit(1)


if __name__ == "__main__":
    if sys.argv[1] == "run":
        run(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), "--mutate" in sys.argv)
    else:
        status(sys.argv[2])
