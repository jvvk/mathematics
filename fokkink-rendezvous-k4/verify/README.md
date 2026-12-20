# Verification for "Tighter bounds for symmetric rendezvous on four locations"

Needs Python 3.11+ with NumPy and a C++17 compiler with signed 128-bit integers. `DU_ZIP` is Du's
public archive, https://github.com/Duke1968/mozart-cafe-verification/releases/download/v1.0.0/Mozart_Cafe_arXiv_Submission_Full.zip
(SHA-256 fe71481d...de1, checked by every script; no code from it is run).

| Command | Checks | Time |
|---|---|---|
| `python3 upper/verify.py` | Theorem 1.1 upper bound, six-word law, restricted optimality | 6 s |
| `python3 lower/verify.py DU_ZIP` | Du's matrix and decomposition (5), small-mass case, Theorem 1.2(2), first plane certificate (3.52034) | 50 s |
| `python3 coupling/global_check.py DU_ZIP` | refined matrix (6), plane certificate, Theorem 1.1 lower bound 42253559/12000000 | 20 s |
| `python3 du_plan_ceiling.py DU_ZIP` | Theorem 1.2(1), exact fixed-point ceiling | 2 min |
| `python3 -I recheck.py DU_ZIP` | independent recheck (no shared code): upper counts, Theorem 1.2(1) | 2 s |
| `python3 -I lower_recheck.py DU_ZIP` | independent recheck of the lower bound: Du's matrix, decomposition (5), small mass, refined matrix, both plane families (exact minima 0.0015501772, 0.0014824038) | 2.5 min, ~8 GB |
| `python3 -I limits_recheck.py DU_ZIP` | independent recheck of Theorem 1.2(2) | 20 s |

`upper/`, `lower/`, `coupling/` are copied unchanged from Codex's work folder
`~/Documents/ChatGPT/robert fokkink/rendezvous` (17 Dec 2026). `coupling/support_check.py` is Codex's
exploratory check (51-history mixtures); the paper does not use it.

Mutation test of recheck.py (17 Dec 2026): wrong charge q3, dropped prescribed suffix move, coordinator
allowed non-removing moves: all killed. Flipping E_ab to pi(a) = b survives as an equivalent mutant
(inversion is a bijection of the 18 permutations).
