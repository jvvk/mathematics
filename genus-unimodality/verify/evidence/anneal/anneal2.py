import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
"""Second search: stay inside the non-log-concave regime and push the log-concavity failure towards the mode.
Objective g = max over indices k with c[k]^2 < c[k-1]c[k+1] of min(log c[k-1]/c[k], log c[k+1]/c[k]).
g > 0 iff the failure is a valley (counterexample).  Forests without a failure are rejected.
Seeds: Chen-Yang trees T_{s,r} (root with s children, each with r leaves), optionally a product of two.
Usage: python3 anneal2.py SEED SECONDS"""
import sys, json, math, random, time
import anneal_lib as L
from zk import Zforest, is_unimodal

def lg(a, b):  # log(a/b) for big ints
    return math.log(a) - math.log(b) if a > 0 and b > 0 else float("-inf")

def g_of(c):
    best = None
    for k in range(1, len(c) - 1):
        if c[k] * c[k] < c[k - 1] * c[k + 1]:
            v = min(lg(c[k - 1], c[k]), lg(c[k + 1], c[k]))
            if best is None or v > best[0]: best = (v, k)
    return best

def score(F):
    if any(L.depth(t) > 6 for t, m in F): return None
    if sum(m * L.deg(t) for t, m in F) > 260: return None
    if sum(m * L.nedges(t) for t, m in F) > 30000: return None
    c = Zforest(tuple((L.freeze(t), m) for t, m in F))
    b = g_of(c)
    if b is None: return None
    return b[0], b[1], c

def main():
    seed, secs = int(sys.argv[1]), float(sys.argv[2])
    rng = random.Random(seed); t0 = time.time(); evals = 0; kept = 0; best = None
    while time.time() - t0 < secs:
        F = [[[0, [[[rng.randint(18, 24), []], rng.randint(44, 89)]]], rng.choice([1, 1, 2])]]
        cur = score(F)
        if cur is None: continue
        T = 0.3
        for it in range(3000):
            if time.time() - t0 > secs: break
            G = L.mutate(F, rng); s = score(G); evals += 1
            if s is None: continue
            kept += 1
            if s[0] > 0 or not is_unimodal(s[2]):
                print("COUNTEREXAMPLE", json.dumps(G), flush=True)
                open("COUNTEREXAMPLE.json", "a").write(json.dumps({"forest": G, "c": [str(x) for x in s[2]]}) + "\n")
            if s[0] >= cur[0] or rng.random() < math.exp((s[0] - cur[0]) / T):
                F, cur = G, s
                if best is None or cur[0] > best[0]:
                    c = cur[2]; k = cur[1]
                    best = (cur[0], k, len(c) - 1, lg(c[k], c[k - 1]), lg(c[k + 1], c[k]), json.dumps(F))
            T = max(0.01, T * 0.9985)
    rec = dict(seed=seed, evals=evals, nonLC_evals=kept, best_g=best[0], k=best[1], degree=best[2],
               slope_below=best[3], slope_above=best[4], forest=best[5])
    open("anneal2.jsonl", "a").write(json.dumps(rec) + "\n")
    print(json.dumps(rec), flush=True)
main()
