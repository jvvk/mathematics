import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
"""Simulated annealing for a non-unimodal product of Z_T (a counterexample to Gross RP1 / Mohar Conj. 10).
Objective: log V, V = max_k min(c[k-1],c[k+1])/c[k]  (V > 1 iff a valley exists).
Constraint sets: (variance cap, degree cap).  Exact integer arithmetic for every evaluation (zk.py).
Usage: python3 anneal.py SEED VARCAP DEGCAP SECONDS   -> appends one JSON line per restart to anneal.jsonl"""
import sys, json, math, random, time, copy
from zk import Zforest, valley, var, is_lc, is_unimodal

def freeze(n): return (n[0], tuple((freeze(c), m) for c, m in n[1]))
def depth(n): return 1 + max((depth(c) for c, m in n[1]), default=0)
def nodes(n, acc):
    acc.append(n)
    for c, m in n[1]: nodes(c, acc)
    return acc
def deg(n):  # matching number upper bound = number of non-leaf vertices
    return 1 + sum(m * deg(c) for c, m in n[1])
def nedges(n): return n[0] + sum(m * (1 + nedges(c)) for c, m in n[1])

def rand_star(rng): return [rng.randint(1, 14), []]

def mutate(F, rng):
    F = copy.deepcopy(F)
    mv = rng.random()
    if mv < 0.08 and len(F) < 3:
        F.append([rand_star(rng), rng.randint(1, 4)]); return F
    if mv < 0.12 and len(F) > 1:
        F.pop(rng.randrange(len(F))); return F
    if mv < 0.20:
        e = rng.choice(F); e[1] = max(1, e[1] + rng.choice([-1, 1])); return F
    t = rng.choice(F)[0]
    n = rng.choice(nodes(t, []))
    mv = rng.random()
    if mv < 0.30:
        n[0] = max(0, n[0] + rng.choice([-2, -1, 1, 2]))
    elif mv < 0.60 and n[1]:
        e = rng.choice(n[1])
        e[1] = max(1, rng.choice([e[1] - 1, e[1] + 1, e[1] * 2, e[1] // 2, e[1] + rng.randint(-8, 8)]))
    elif mv < 0.75:
        n[1].append([rand_star(rng), rng.choice([1, 1, 2, 3, 5, 10, 30])])
    elif mv < 0.87 and n[1]:
        n[1].pop(rng.randrange(len(n[1])))
    elif mv < 0.94 and n[1]:
        e = rng.choice(n[1]); e[0] = [rng.randint(0, 3), [[e[0], rng.choice([1, 2, 5, 20])]]]
    else:
        n[0], n[1] = rng.randint(0, 3), [[[n[0], n[1]], rng.choice([1, 2, 5, 20])]]
    return F

def score(F, varcap, degcap):
    if any(depth(t) > 6 for t, m in F): return None
    if sum(m * deg(t) for t, m in F) > degcap: return None
    if sum(m * nedges(t) for t, m in F) > 20000: return None
    c = Zforest(tuple((freeze(t), m) for t, m in F))
    if len(c) < 3: return None
    v = var(c)
    if v > varcap: return None
    V, k = valley(c)
    return math.log(V) if V > 0 else -1e9, v, k, c

def main():
    seed, varcap, degcap, secs = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    rng = random.Random(seed); t0 = time.time(); evals = 0; nonlc = 0
    best = None
    while time.time() - t0 < secs:
        F = [[[0, [[rand_star(rng), rng.randint(2, 20)]]], 1]]
        cur = score(F, varcap, degcap)
        if cur is None: continue
        T = 0.05
        for it in range(4000):
            if time.time() - t0 > secs: break
            G = mutate(F, rng); s = score(G, varcap, degcap); evals += 1
            if s is None: continue
            if not is_lc(s[3]): nonlc += 1
            if s[0] > 0:
                print("COUNTEREXAMPLE", json.dumps(G), s[3], flush=True)
                open("COUNTEREXAMPLE.json", "a").write(json.dumps({"forest": G, "c": [str(x) for x in s[3]]}) + "\n")
            if s[0] >= cur[0] or rng.random() < math.exp((s[0] - cur[0]) / T):
                F, cur = G, s
                if best is None or cur[0] > best[0]: best = (cur[0], cur[1], cur[2], len(cur[3]) - 1, json.dumps(F))
            T = max(0.002, T * 0.999)
    rec = dict(seed=seed, varcap=varcap, degcap=degcap, evals=evals, nonLC_seen=nonlc,
               best_logV=best[0], var=best[1], k=best[2], degree=best[3], forest=best[4])
    open("anneal.jsonl", "a").write(json.dumps(rec) + "\n")
    print(json.dumps({k: rec[k] for k in rec if k != "forest"}), flush=True)
main()
