"""Deterministic witnesses for Lemma 3.7 (key exchange). Each witness is an instance with a maximum packing found by
the search with the |D| tie-break dropped. Checks: (1) that packing has maximum size but violates the key-exchange
property (check_one returns exactly 'key exchange'); (2) it does not have maximum |D|; (3) every maximum packing with
maximum |D| passes all assertions. Exits nonzero otherwise."""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import local4b as L4
W = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "keyx_witnesses.json")))
ok = len(W) == 3
for w in W:
    n = w["n"]; E = [tuple(e) for e in w["E"]]; L = [set(x) for x in w["L"]]
    col = {tuple(e): s for e, s in w["col"]}
    # validate the stored packing before anything else: real edges, list colours, proper at every vertex
    Es = set(E)
    valid = all(e in Es for e in col) and all(s in L[e[0]] and s in L[e[1]] for e, s in col.items())
    seen = set()
    for (u, x), s in col.items():
        valid &= (u, s) not in seen and (x, s) not in seen
        seen |= {(u, s), (x, s)}
    if not valid:
        print(f"n={n}: stored witness is not a proper list packing of the instance")
        sys.exit(1)
    nu, cols = L4.packings(n, E, L, False)
    st = {k: 0 for k in ["with_B_edges", "with_Bdeg2", "with_heavy", "cycles", "odd_cycles", "key_exchange_edges", "T_skipped"]}
    bad = L4.check_one(n, E, L, col, nu, dict(st))
    Dsize = lambda c: sum(1 for u, x in E if (L[u] - {s for e, s in c.items() if u in e}) & (L[x] - {s for e, s in c.items() if x in e}))
    good = [L4.check_one(n, E, L, c, nu, dict(st)) for c in cols]
    print(f"n={n} nu={nu} |col|={len(col)} witness={bad} |D| witness={Dsize(col)} tie-broken |D|={Dsize(cols[0])} tie-broken fails={[g for g in good if g]}")
    ok &= len(col) == nu and bad == "key exchange" and Dsize(col) < Dsize(cols[0]) and not any(good)
if not ok:
    sys.exit(1)
print("all witnesses behave as Lemma 3.7 predicts")
