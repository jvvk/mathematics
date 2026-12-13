"""Run Claude's T2 checker (claude-verify2/local4b.check_one) on Codex's odd-B-cycle construction (route2 stress2.py),
over ALL maximum packings with maximum |D| (not only Codex's chosen one)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import local4b as L4
L4.CAP = 5000
ok = True
for n in (5, 7, 9):
    E = [(i, (i + 1) % n) for i in range(n)] + [(i, n + i) for i in range(n)] + [(n + i, 2 * n + i) for i in range(n)]
    p = [2, 4] * (n // 2) + [8]; m = [16 << i for i in range(n)]; q = [16 << n for i in range(n)]
    Lb = [1 | p[i] | p[i - 1] | m[i] for i in range(n)] + [1 | a | b for a, b in zip(m, q)] + [a | b for a, b in zip(m, q)]
    L = [{k for k in range(40) if x >> k & 1} for x in Lb]
    E = sorted((min(a, b), max(a, b)) for a, b in E)
    nu, cols = L4.packings(3 * n, E, L, False)
    st = {k: 0 for k in ["with_B_edges", "with_Bdeg2", "with_heavy", "cycles", "odd_cycles", "key_exchange_edges", "T_skipped"]}
    L4.T_LIMIT = 22 if n <= 7 else 18  # exhaustive T for lengths 5 and 7
    fails = [f for f in (L4.check_one(3 * n, E, L, c, nu, st) for c in cols) if f]
    print(f"n={n} nu={nu} tie-broken packings={len(cols)} max|L|={max(map(len, L))} fails={fails} {st}")
    ok &= not fails and st["odd_cycles"] >= 1 and st["key_exchange_edges"] >= n and (n > 7 or st["T_skipped"] == 0)
if not ok:
    sys.exit(1)
print("all assertions passed")
